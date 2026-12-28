import Lean

/-! # Restating theorems over a changed predicate

`copy targets` translates each theorem T into `Gap.T`. A constant is
*touched* if it is a seed, a definition or inductive type whose value,
constructors or type mention a touched constant, or a theorem whose
statement does. Touched constants are translated on demand, everything
else is cited unchanged, in particular every stored kernel check.
The kernel checks each new declaration. A constant that already has a
translation in the environment, perhaps written by hand, is not redone. -/
namespace Gap
open Lean Meta Elab Command

def rename : Name → Name
  | .anonymous => `Gap
  | .str p s => .str (rename p) s
  | .num p k => .num (rename p) k

structure Stats where
  count : Nat := 0
  nanos : Nat := 0
  worst : Nat := 0
  worstName : Name := .anonymous

structure State where
  touched : Std.HashMap Name Bool := {}
  made : Stats := {}
  failed : Array (Name × String) := #[]
  slow : Array (Nat × Name) := #[]
  /-- touched inductive types, for primitive projections -/
  structs : NameSet := {}

abbrev M := StateRefT State CoreM

variable (seeds : NameSet) (root : Name)

def ours (n : Name) : M Bool := do
  let env ← getEnv
  match env.getModuleIdxFor? n with
  | some i => return env.header.moduleNames[i.toNat]!.getRoot == root
  | none => return false

partial def touched (n : Name) : M Bool := do
  if seeds.contains n then
    if ((← getEnv).find? n).any (·.isInductive) then
      modify fun s => { s with structs := s.structs.insert n }
    return true
  if let some b := (← get).touched[n]? then return b
  unless ← ours root n do
    return false
  -- inductive types may refer to themselves
  modify fun s => { s with touched := s.touched.insert n false }
  let some c := (← getEnv).find? n | return false
  let mut es := #[c.type]
  match c with
  | .defnInfo d => es := es.push d.value
  | .opaqueInfo d => es := es.push d.value
  | .inductInfo i => for k in i.ctors do
      es := es.push ((← getEnv).find? k).get!.type
  | .ctorInfo k => return ← finish n (← touched k.induct)
  | .recInfo r => return ← finish n (← touched r.getMajorInduct)
  | _ => pure ()
  let mut b := false
  for e in es do
    for u in e.getUsedConstants do
      if u != n && (← touched u) then b := true; break
    if b then break
  if b && c.isInductive then modify fun s => { s with structs := s.structs.insert n }
  finish n b
where finish (n : Name) (b : Bool) : M Bool := do
  modify fun s => { s with touched := s.touched.insert n b }
  return b

def translate (e : Expr) : M Expr := do
  let mut S : NameSet := {}
  for u in e.getUsedConstants do
    if ← touched seeds root u then S := S.insert u
  return e.replace fun
    | .const n us => if S.contains n then some (.const (rename n) us) else none
    | _ => none

/-- `Expr.replace` with a renaming that also reaches primitive projections. -/
partial def renameProj (S : NameSet) (e : Expr) : Expr :=
  if (e.find? fun | .proj s _ _ => S.contains s | _ => false).isNone then e else
  e.replace fun
    | .proj s i b => if S.contains s then some (.proj (rename s) i (renameProj S b)) else none
    | _ => none

partial def copy1 (n : Name) : M Unit := do
  if (← getEnv).contains (rename n) then return
  let some c := (← getEnv).find? n | throwError "unknown {n}"
  -- the parts it needs come first
  let mut deps := c.type.getUsedConstants
  if let some v := c.value? (allowOpaque := true) then deps := deps ++ v.getUsedConstants
  if let .inductInfo i := c then
    for k in i.ctors do deps := deps ++ ((← getEnv).find? k).get!.type.getUsedConstants
  if let .ctorInfo k := c then copy1 k.induct; return
  if let .recInfo r := c then copy1 r.getMajorInduct; return
  for u in deps do
    if u != n && !((← getEnv).contains (rename u)) && (← touched seeds root u) then copy1 u
  let t0 ← IO.monoNanosNow
  let tr (e : Expr) : M Expr := do
    let e ← translate seeds root e
    return renameProj (← get).structs e
  let decl : Declaration ← match c with
    | .thmInfo t => do
        let ty ← tr t.type; let v ← tr t.value
        pure (Declaration.thmDecl { name := rename n, levelParams := t.levelParams, type := ty, value := v })
    | .defnInfo d => do
        let ty ← tr d.type; let v ← tr d.value
        pure (Declaration.defnDecl { name := rename n, levelParams := d.levelParams, type := ty, value := v, hints := d.hints, safety := d.safety })
    | .opaqueInfo d => do
        let ty ← tr d.type; let v ← tr d.value
        pure (Declaration.opaqueDecl { name := rename n, levelParams := d.levelParams, type := ty, value := v, isUnsafe := d.isUnsafe })
    | .inductInfo i => do
        modify fun s => { s with touched := s.touched.insert n true }
        let ks ← i.ctors.mapM fun k => do
          let ty ← tr ((← getEnv).find? k).get!.type
          return ({ name := rename k, type := ty } : Constructor)
        let ty ← tr i.type
        pure (Declaration.inductDecl i.levelParams i.numParams [{ name := rename n, type := ty, ctors := ks }] false)
    | _ => throwError "{n}: this kind of constant is not translated"
  let before ← getEnv
  try
    addDecl decl
  catch e =>
    -- a rejected declaration must not stay behind as an axiom
    setEnv before
    let msg ← e.toMessageData.toString
    modify fun s => { s with failed := s.failed.push (n, msg) }
    throw e
  let dt := (← IO.monoNanosNow) - t0
  let add (s : Stats) : Stats :=
    { count := s.count+1, nanos := s.nanos+dt,
      worst := max s.worst dt, worstName := if dt > s.worst then n else s.worstName }
  modify fun s => { s with made := add s.made, slow := if dt > 50000000 then s.slow.push (dt, n) else s.slow }

/-- Translate the theorems of a module, or all listed names. -/
elab "copy_module " m:ident " over " ss:ident* : command => liftCoreM do
  let env ← getEnv
  let seeds := ss.foldl (fun S i => S.insert i.getId) ({} : NameSet)
  let root := m.getId.getRoot
  let some i := env.getModuleIdx? m.getId | throwError "no module {m.getId}"
  let names := env.header.moduleData[i]!.constNames
  let (bad, s) ← (do
    let mut bad := 0
    for n in names do
      if ← touched seeds root n then
        try copy1 seeds root n catch _ => bad := bad+1
    return bad : M Nat).run {}
  let ms (k : Nat) := (k / 10000).toFloat / 100
  let per := if s.made.count = 0 then 0 else s.made.nanos / s.made.count
  logInfo m!"{m.getId}: {s.made.count} new, total {ms s.made.nanos} ms, mean {ms per} ms, worst {ms s.made.worst} ms ({s.made.worstName}), failed targets {bad}, failures {s.failed.size}"
  for (n,e) in s.failed.toList.take 5 do logInfo m!"FAILED {n}: {e.take 1500}"
  for (t,n) in (s.slow.qsort fun a b => a.1 > b.1).toList.take 8 do logInfo m!"  {ms t} ms {n}"
  if bad > 0 then throwError "{m.getId}: {bad} theorems were not restated"

/-- Translate single theorems, for use before a theorem written by hand. -/
elab "copy_theorems " ns:ident* " over " ss:ident* : command => liftCoreM do
  let seeds := ss.foldl (fun S i => S.insert i.getId) ({} : NameSet)
  let _ ← (do for n in ns do copy1 seeds `Half n.getId : M Unit).run {}

def countIn (seeds : NameSet) (p : String) : M String := do
  let env ← getEnv
  let mut n : Nat := 0
  let mut most : Nat := 0
  let mut all : Nat := 0
  let mut mods : Nat := 0
  for i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!.toString
    if m.startsWith p then
      let mut k : Nat := 0
      for c in env.header.moduleData[i]!.constNames do
        if (env.find? c).any (·.isTheorem) then
          if ← touched seeds `Half c then k := k+1
      if k > 0 then mods := mods+1
      n := n+k
      most := max most k
      all := all+1
  return s!"{p}: {all} modules, {mods} with touched theorems, {n} theorems, at most {most} in one"

/-- Count the touched theorems of the modules whose name starts with a given text. -/
elab "count_modules " ps:str* " over " ss:ident* : command => liftCoreM do
  let seeds := ss.foldl (fun S i => S.insert i.getId) ({} : NameSet)
  let (r, _) ← (ps.toList.mapM fun p => countIn seeds p.getString : M (List String)).run {}
  for l in r do logInfo m!"{l}"

end Gap
