import Gap.Mixed
/-! # Flat blocks and blocks with weights at most two, with the rate

The proofs are those of Flat, FlatTest, FlatSorted, MixedReduce and TwoContacts,
with a level L in place of 2/π. -/
open Halfspace Halfspace.Two

copy_theorems Halfspace.Two.Stable.mono over Halfspace.Two.Stable Halfspace.Two.MixedAt

section
open Halfspace.Y
namespace Gap.Halfspace.Y
open Real Finset Two
noncomputable section
variable {n q : ℕ} {a c : Fin n → ℝ} {b d : Fin q → ℝ} {μ δ L : ℝ}
lemma deficit_of_failure (hn : 0 < n) (he : Even n) (ha : ∑ i, a i = 0)
    (hv : dot a a + dot b b = 1) (hδ : 0 < δ) (hδ' : δ ≤ 0.714)
    (hμ : 0.714 ≤ μ) (target : L < pn n^2 * (n + μ^2))
    (hf : Strict (G.flat n q + δ • Fin.append a b))
    (hw : W (G.flat n q + δ • Fin.append a b) ≤ L) : Deficit a b μ := by
  refine ⟨ha, hv, fun x y => ?_, fun c d hc hu hs => ?_⟩
  · have h := hf (join finSumFinEquiv (x.val, y))
    rw [lin_add, lin_smul, G.lin_flat, G.lin_split, G.front_append, G.back_append,
      (block_zero he x.val).mpr x.property, zero_add] at h
    exact right_ne_zero_of_mul h
  · have ho : dot (G.flat n q) (Fin.append c d) = 0 := by rw [G.dot_flat, G.front_append, hc]
    have ht := switch_test hδ hδ' hμ hf (safe_append hs) ho
      (by rw [G.dot_split, G.front_append, G.back_append, hu])
    rw [F, G.flat_moment hn he, G.flat_norm, support_flat hn he hc] at ht
    by_contra! h
    have hp := pn_pos n
    have hh : ((n:ℝ)+μ^2)*pn n ≤ √(((n:ℝ)+μ^2)*W (G.flat n q + δ • Fin.append a b)) := by
      apply le_trans _ ht
      linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ μ * pn n by
        have : 0 ≤ μ := by linarith
        positivity)]
    have hd : 0 < (n:ℝ) + μ^2 := by positivity
    have h0 : 0 ≤ W (G.flat n q + δ • Fin.append a b) := sum_nonneg fun _ _ => sq_nonneg _
    have h2 := pow_le_pow_left₀ (by positivity) hh 2
    rw [sq_sqrt (mul_nonneg hd.le h0)] at h2
    linarith only [h2, mul_lt_mul_of_pos_left (hw.trans_lt target) hd]
end
end Gap.Halfspace.Y
end

section
open Halfspace.G
namespace Gap.Halfspace.G
open Real Finset
noncomputable section
variable {n q : ℕ} {a v : Fin (n+q) → ℝ} {τ μ L : ℝ}
/-- In the orthogonal decomposition of the normalized form, divide out the
positive coefficient of the block before testing changes of sign. -/
lemma flat_deficit (hn : 0 < n) (he : Even n) (ha : Bad 0.63662 a) (hw : W a ≤ L)
    (hp : 0 < dot a (flat n q))
    (hcap : (n:ℝ)^2 ≤ dot a (flat n q)^2 * (n + 0.714^2))
    (ht : 0 < τ) (hv : dot v v = 1) (ho : dot (flat n q) v = 0)
    (heq : a = (dot a (flat n q) / n) • flat n q + τ • v)
    (hu : (dot a (flat n q) / n)^2 * n + τ^2 = 1)
    (hμ : 0.714 ≤ μ) (target : L < Y.pn n^2 * (n + μ^2)) :
    Y.Deficit (front n v) (back n v) μ := by
  let α := dot a (flat n q) / n
  have hα : 0 < α := by unfold α; positivity
  have hd : τ/α ≤ 0.714 := by
    rw [div_le_iff₀ hα]
    apply le_of_sq_le_sq _ (by positivity)
    have h : 1 ≤ α^2*((n:ℝ)+0.714^2) := by
      unfold α
      rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul]
      exact hcap
    change α^2*n + τ^2 = 1 at hu
    linarith
  have hscale : a = α • (flat n q + (τ/α) • v) := by
    rw [smul_add,smul_smul,mul_div_cancel₀ _ hα.ne']
    exact heq
  rw [dot_split] at hv
  rw [dot_flat] at ho
  apply Y.deficit_of_failure hn he ho hv (div_pos ht hα) hd hμ target
  · rw [Y.append_parts]
    intro x hx
    apply ha.free x
    rw [hscale,lin_smul,hx,mul_zero]
  · rw [Y.append_parts,← W_smul _ hα,← hscale]
    exact hw
lemma four_case714 {a : Fin (4+q) → ℝ} (lev : FlatLevel 4 L) (ha : Bad 0.63662 a)
    (hw : W a ≤ L) (hp : 0 < dot a (flat 4 q))
    (hcap : (4:ℝ)^2 ≤ dot a (flat 4 q)^2 * (4+0.714^2)) : False := by
  have he : Even 4 := by decide
  obtain ⟨l,v,hl0,hv,ho,heq,hu⟩ := perpendicular ha.unit ha.free (flat_norm 4 q)
    (by norm_num) (flat_zero he)
  have htarget : 2/π < Y.pn 4^2 * ((4:ℕ) + (0.726:ℝ)^2) := by
    apply lt_of_le_of_lt (show 2 / π ≤ (2 : ℝ)/3.14159265 from
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [pi_gt_d20]))
    norm_num [Y.pn, Nat.choose]
  have hm := flat_deficit (μ := 0.726) (by decide) he ha hw hp (by norm_num at hcap ⊢; exact hcap)
    hl0 hv ho heq hu (by norm_num) (lev 0 htarget)
  norm_num at hu
  have hl : 1.81 ≤ dot a (flat 4 q) := by nlinarith
  have hfront (i : Fin 4) :
      front 4 a i = dot a (flat 4 q) / 4 + l * front 4 v i := by
    have hh := congrFun heq (Fin.castAdd q i)
    simpa only [front, G.flat, Fin.append_left, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      mul_one, Nat.cast_ofNat] using hh
  have hsort : Antitone (front 4 v) := by
    intro i j hij
    have hh : front 4 a j ≤ front 4 a i := ha.sorted (show Fin.castAdd q i ≤ Fin.castAdd q j from hij)
    rw [hfront, hfront] at hh
    exact (mul_le_mul_iff_right₀ hl0).mp (le_of_add_le_add_left hh)
  obtain ⟨h1,h2⟩ := four_shape714 hv ho hsort hm
  let p := fstSum a
  let r := sndSum a
  let s := fstSum v - sndSum v
  have he1 : p+r = dot a (flat 4 q) := by
    rw [dot_comm, dot_flat, ← head_front, ← both_head]
  have he2 : p-r = l*s := by
    unfold p r s fstSum sndSum
    rw [hfront, hfront, hfront, hfront]
    ring
  rw [← he1] at hl hu
  change 1 < s at h1
  change 1 - s^2/4 < 0.2^2 at h2
  have hg : (p^2+r^2)/2 ≤ 1 := pair_energy ha (by omega) (fst_head a).symm (both_head a).symm
  have hsmall : l ≤ 0.426 := by nlinarith
  have hdiff : l < p-r := by nlinarith
  have hd : p-r ≤ 2*l := by nlinarith
  let t := √(1-(p^2+r^2)/2)
  have ht0 : 0 ≤ t := sqrt_nonneg _
  have ht2 : t^2 = 1-(p^2+r^2)/2 := sq_sqrt (by linarith)
  have ht3 : t^2 < (0.2*l)^2 := by
    linarith [congrArg (fun x => x^2) he2, mul_lt_mul_of_pos_left h2 (by positivity : 0 < l^2)]
  have ht1 : t < 0.2*l := lt_of_pow_lt_pow_left₀ 2 (by positivity) ht3
  exact joint_test ha (by norm_num) (p := p) (r := r) rfl rfl (by linarith) (by linarith) ht0 ht2
theorem sorted_flat (lev : FlatLevel n L) (hn : 0 < n) (he : Even n) (ha : Bad 0.63662 a) (hw : W a ≤ L)
    (hp : 0 < dot a (flat n q))
    (hcap : (n:ℝ)^2 ≤ dot a (flat n q)^2 * (n + 0.714^2)) : False := by
  obtain ⟨m,hm⟩ := he.two_dvd
  rcases (show n = 2 ∨ n = 4 ∨ (n = 6 ∨ n = 8 ∨ n = 10) ∨ 12 ≤ n by omega) with h|h|h|h
  · subst h
    have h1 : √0.63662 ≤ (1.24:ℝ)/2 + 0.37*√(1-1.24^2/2) := by
      have h2 : 0.4808 ≤ √(1-(1.24:ℝ)^2/2) := le_sqrt_of_sq_le (by norm_num)
      linarith [show √0.63662 ≤ 0.79789 from sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩]
    have h2 := pair_case ha (by norm_num) (by norm_num) h1
    norm_num at hcap
    nlinarith
  · subst h
    exact four_case714 lev ha hw hp (by norm_num at hcap ⊢; exact hcap)
  · have hc : ∃ M A H R e L, Y.SmallCase n M A H R e L := by
      rcases h with rfl|rfl|rfl
      · exact ⟨_,_,_,_,_,_,Y.SmallCase.six⟩
      · exact ⟨_,_,_,_,_,_,Y.SmallCase.eight⟩
      · exact ⟨_,_,_,_,_,_,Y.SmallCase.ten⟩
    obtain ⟨M,A,H,R,e,L,c⟩ := hc
    obtain ⟨l,v,hl,hv,ho,heq,hu⟩ := perpendicular ha.unit ha.free (flat_norm n q)
      (by positivity) (flat_zero he)
    have ht : 0.714 ≤ (M:ℝ)/100000 := by cases c <;> norm_num
    have hb := flat_deficit hn he ha hw hp hcap hl hv ho heq hu ht (by
        have htar := c.target
        cases c
        · exact lev 2 htar
        · exact lev 3 htar
        · exact lev 4 htar)
    exact c.impossible hb.center hb.unit hb
  obtain ⟨l,v,hl,hv,ho,heq,hu⟩ := perpendicular ha.unit ha.free (flat_norm n q)
    (by positivity) (flat_zero he)
  have hb := flat_deficit hn he ha hw hp hcap hl hv ho heq hu
    (le_sqrt_of_sq_le (by norm_num)) (lev 1 (Y.large_target h he))
  exact hb.large_false h he
end
end Gap.Halfspace.G
end

namespace Gap.Halfspace.Two
open Real Finset
noncomputable section
variable {h m n q : ℕ} {k : Fin n → ℤ}
lemma of_cap {r L : ℝ} (hr : 0 ≤ r)
    (win : ∀ {q : ℕ} (v : Fin (h+m+q) → ℝ) (δ : ℝ), dot v v = 1 →
      dot (G.mixed h m q) v = 0 → 0 < δ → δ ≤ r →
      Strict (G.mixed h m q + δ • v) → L < W (G.mixed h m q + δ • v)) (hh : 0 < h) (hm : 2 ≤ m) (he : Even m)
    {a : Fin (h+m+q) → ℝ} (ha : dot a a = 1) (hf : Strict a)
    (hp : 0 < G.score a h m)
    (hc : (4*(h:ℝ)+m)^2 ≤ G.score a h m ^ 2 * (4*h+m+r^2)) :
    L < W a := by
  rw [G.score_mixed] at hp hc
  have hn : dot (G.mixed h m q) (G.mixed h m q) = 4*(h:ℝ)+m := by
    rw [G.mixed_norm]; push_cast; rfl
  obtain ⟨τ,v,hτ,hv,ho,heq,hu⟩ := G.perpendicular ha hf hn (by positivity) (G.mixed_zero hm he)
  let α := dot a (G.mixed h m q) / (4*h+m)
  have hα : 0 < α := by unfold α; positivity
  have hd : τ/α ≤ r := by
    rw [div_le_iff₀ hα]
    apply le_of_sq_le_sq _ (mul_nonneg hr hα.le)
    have hs : 1 ≤ α^2*(4*h+m+r^2) := by
      unfold α
      rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul]
      exact hc
    change α^2*(4*h+m) + τ^2 = 1 at hu
    linarith
  have hscale : a = α • (G.mixed h m q + (τ/α) • v) := by
    rw [smul_add,smul_smul,mul_div_cancel₀ _ hα.ne']
    exact heq
  rw [hscale,W_smul _ hα]
  apply win v _ hv ho (div_pos hτ hα) hd
  intro x hx
  apply hf x
  rw [hscale,lin_smul,hx,mul_zero]
lemma pure_twos {n : ℕ} {L : ℝ} {a : Fin (n+q) → ℝ} (lev : FlatLevel n L) (odd : OddLevel n L)
    (hn : 0 < n) (ha : G.Bad 0.63662 a) (hw : W a ≤ L) (hp : 0 < G.score a n 0)
    (hc : (4*(n:ℝ))^2 ≤ G.score a n 0 ^ 2 * (4*n + 0.7^2)) : False := by
  have h : G.score a n 0 = 2 * dot a (G.flat n q) := by
    rw [G.score, Nat.add_zero, dot_comm, G.dot_flat, G.head_front]; ring
  rw [h] at hp hc
  have h0 : 0 < dot a (G.flat n q) := by linarith
  rcases Nat.even_or_odd n with he|ho
  · exact Gap.Halfspace.G.sorted_flat lev hn he ha hw h0 (by nlinarith [sq_nonneg (dot a (G.flat n q))])
  refine hw.not_gt ?_
  replace hc : (n:ℝ)^2 ≤ dot a (G.flat n q)^2 * (n + 0.35^2) := by linarith
  obtain ⟨j,rfl⟩ := ho
  have ht : 0 < tie j := by rw [← Y.pn_even]; exact Y.pn_pos _
  have hs := G.odd_moment j q a
  rw [dot_comm] at hs
  refine lt_of_lt_of_le ?_ ((pow_le_pow_left₀ (mul_pos ht h0).le hs 2).trans
    (W_ge_abs a ((dot_self_eq a).symm.trans ha.unit)))
  push_cast at hc
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ (2*(j:ℝ)+1)+0.35^2 by positivity)
  linarith only [odd j rfl, mul_le_mul_of_nonneg_left hc (sq_nonneg (tie j))]

lemma sorted_two {r L : ℝ} (l1 : FlatLevel h L) (l2 : OddLevel h L) (l3 : FlatLevel m L) (hr : 0 ≤ r) (hr' : r ≤ 0.7) (win : 0 < h → 2 ≤ m →
      ∀ {q : ℕ} (v : Fin (h+m+q) → ℝ) (δ : ℝ), dot v v = 1 →
      dot (G.mixed h m q) v = 0 → 0 < δ → δ ≤ r →
      Strict (G.mixed h m q + δ • v) → L < W (G.mixed h m q + δ • v)) (he : Even m)
    {a : Fin (h+m+q) → ℝ} (ha : G.Bad 0.63662 a) (hw : W a ≤ L)
    (hp : 0 < G.score a h m)
    (hc : (4*(h:ℝ)+m)^2 ≤ G.score a h m ^ 2 * (4*h+m+r^2)) :
    False := by
  have hc' := hc.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (pow_le_pow_left₀ hr hr' 2))
    (sq_nonneg _))
  by_cases hm : m = 0
  · subst m
    simp only [Nat.cast_zero,add_zero] at hc'
    have hh : 0 < h := by
      by_contra! h0
      have : h = 0 := by omega
      simp [G.score,G.headSum,this] at hp
    exact pure_twos l1 l2 hh ha hw hp hc'
  by_cases hh : h = 0
  · subst h
    simp only [Nat.cast_zero,mul_zero,zero_add] at hc'
    have hn : 0 < m := by omega
    have aux {N : ℕ} (x : Fin N → ℝ) (hN : m ≤ N) (hx : G.Bad 0.63662 x)
        (hw' : W x ≤ L) (hp' : 0 < G.score x 0 m)
        (hc'' : (m:ℝ)^2 ≤ G.score x 0 m ^ 2 * (m + 0.7^2)) : False := by
      obtain ⟨q',rfl⟩ := Nat.exists_eq_add_of_le hN
      rw [G.score_flat] at hp' hc''
      exact Gap.Halfspace.G.sorted_flat l3 hn he hx hw' hp' (by nlinarith [sq_nonneg (dot x (G.flat m q'))])
    exact aux a (by omega) ha hw hp hc'
  have hm' : 2 ≤ m := by have := he.two_dvd; omega
  exact hw.not_gt (of_cap hr (win (by omega) hm') (by omega) hm' he ha.unit ha.free hp hc)
lemma reduce_two_at {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 0.7) (hd : 0 < mass k) (he : (∑ i, k i) % 2 = 0) (hk : ∀ i, |k i| ≤ 2)
    (win : 0 < count k 2 → 2 ≤ count k 1 → MixedAt (count k 2) (count k 1) (Table.radius (count k 2) (count k 1)) ∧
      r ≤ Table.radius (count k 2) (count k 1)) :
    Stable k r := by
  obtain ⟨h,m,hh,hm,he',hn,hsize,hscore⟩ := split_two hk he
  rw [← hh,← hm] at win
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le hn
  intro w ho hw hf
  let v := vec k + w
  have hv : dot v v = mass k + dot w w := by rw [show v = _ from rfl,dot_add_self,ho,mass]; ring
  have hs : dot v (vec k) = mass k := by
    rw [dot_comm,show v = _ from rfl,dot_add_right,ho,add_zero]; rfl
  have hpos : 0 < dot v v := by rw [hv]; exact add_pos_of_pos_of_nonneg hd (dot_self_nonneg _)
  have hne : v ≠ 0 := fun h => hpos.ne' ((dot_self_eq_zero v).mpr h)
  have hp := inv_pos.mpr (hat_pos hne)
  have hdot : 0 < dot (hat v) (vec k) := by rw [hat_dot,hs]; exact mul_pos hp hd
  have hcap : mass k^2 ≤ dot (hat v) (vec k)^2 * (mass k + r^2) := by
    rw [hat_dot,hs,mul_pow,inv_pow,sq_sqrt hpos.le,inv_mul_eq_div,div_mul_eq_mul_div,
      le_div_iff₀ hpos,hv]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hw) (sq_nonneg _)
  let b := fun i => |hat v i|
  let σ := Tuple.sortDesc b
  let a := fun i => b (σ i)
  have ha : Antitone a := Tuple.antitone_sortDesc b
  have hl : dot (hat v) (vec k) ≤ G.score a h m := hscore (hat v) σ ha
  have hu : dot a a = 1 := by
    simp only [dot_self_eq,a,b,sq_abs]
    rw [Equiv.sum_comp σ (fun i => hat v i ^ 2), ← dot_self_eq, hat_self hne]
  have hfn : Strict (hat v) := by
    intro x
    rw [hat,lin_smul]
    exact mul_ne_zero hp.ne' (hf x)
  by_contra! hw'
  have hweight : W a ≤ 2/π+rate (mass k) := by
    rw [show W a = W b from G.sort_weight b σ, show W b = W (hat v) from (X.reflect _).1,
      hat,W_smul v hp]
    exact hw'
  have hsmall : W a < 0.63662 :=
    hweight.trans_lt (level_lt _)
  have hmoment := (W_ge_abs a ((dot_self_eq a).symm.trans hu)).trans_lt hsmall
  have hbad : G.Bad 0.63662 a := by
    refine ⟨ha,fun i => abs_nonneg _,hu,fun x => ?_,hsmall,?_,hmoment⟩
    · rw [show lin a x = lin b (G.shuffle σ x) from (G.shuffled_lin σ x b).symm]
      exact (X.reflect _).2 hfn _
    · intro i
      exact ((le_abs_self _).trans (abs_le_first a i)).trans (by nlinarith)
  rw [hsize] at hcap
  rw [hsize] at hweight
  have mono (j : ℕ) (hj : j ≤ 4*h+m) : 2/π+rate (4*(h:ℝ)+m) ≤ 2/π+rate j :=
    add_le_add le_rfl (rate_anti (by exact_mod_cast hj))
  refine sorted_two ((rate_flat h).mono (mono h (by omega))) ((rate_odd h).mono (mono h (by omega)))
    ((rate_flat m).mono (mono m (by omega))) hr hr' (fun h1 h2 q' v' δ hv' ho' hδ hδ' hf' => ?_) he' hbad hweight (hdot.trans_le hl)
    (hcap.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hdot.le hl 2) (by positivity)))
  obtain ⟨win',hrr⟩ := win h1 h2
  unfold Gap.Halfspace.Two.MixedAt at win'
  obtain ⟨hg,hx⟩ := win' v' δ hv' ho' hδ (hδ'.trans hrr) hf'
  refine lt_of_le_of_lt (add_le_add le_rfl ?_) hx
  have := rate_mixed h m hg
  push_cast at this
  exact this
end
end Gap.Halfspace.Two

namespace Gap.Halfspace.Two
open Real Finset
noncomputable section
variable {m n q : ℕ} {k : Fin m → ℤ} {a : Fin m → ℝ}
/-- The closed .714 score cap for signed flats. -/
theorem flat_cap (hk : flat k) (hd : 0 < mass k) (he : (∑ i, k i) % 2 = 0)
    (ha : dot a a = 1) (hf : Strict a) (hp : 0 < dot a (vec k))
    (hc : mass k ^ 2 ≤ dot a (vec k)^2 * (mass k + 0.714^2)) : 2/π+rate (mass k) < W a := by
  obtain ⟨n,hn,he',hnm,hm⟩ := hk.size hd he
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le hnm
  by_contra! hw
  let b := fun i => |a i|
  let σ := Tuple.sortDesc b
  let u := fun i => b (σ i)
  have hs : Antitone u := Tuple.antitone_sortDesc b
  have hscore : dot a (vec k) ≤ dot u (G.flat n q) := hk.head hm a σ hs
  have hu : dot u u = 1 := by
    simp only [dot_self_eq,u,b,sq_abs]
    rw [Equiv.sum_comp σ (fun i => a i ^ 2), ← dot_self_eq, ha]
  have hweight : W u ≤ 2/π+rate (mass k) := by
    rw [show W u = W b from G.sort_weight b σ, show W b = W a from (X.reflect a).1]
    exact hw
  have hsmall : W u < 0.63662 := by
    exact hweight.trans_lt (level_lt _)
  have hmoment := (W_ge_abs u ((dot_self_eq u).symm.trans hu)).trans_lt hsmall
  have hbad : G.Bad 0.63662 u := by
    refine ⟨hs,fun i => abs_nonneg _,hu,fun x => ?_,hsmall,?_,hmoment⟩
    · rw [show lin u x = lin b (G.shuffle σ x) from (G.shuffled_lin σ x b).symm]
      exact (X.reflect _).2 hf _
    · intro i
      exact ((le_abs_self _).trans (abs_le_first u i)).trans (by nlinarith)
  rw [hm] at hc hweight
  exact Gap.Halfspace.G.sorted_flat (rate_flat n) hn he' hbad hweight (hp.trans_le hscore)
    (hc.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hscore 2) (by positivity)))
/-- Blocks §8, fifth alternative. All coordinates, including every zero of k,
enter the Euclidean bound on w. -/
theorem flat_stable (k : Fin m → ℤ) (hd : 0 < mass k)
    (he : (∑ i, k i) % 2 = 0) (hk : flat k) : Stable k 0.714 := by
  intro w ho hw hf
  let v := vec k + w
  have hv : dot v v = mass k + dot w w := by rw [show v = _ from rfl,dot_add_self,ho,mass]; ring
  have hs : dot v (vec k) = mass k := by
    rw [dot_comm,show v = _ from rfl,dot_add_right,ho,add_zero]; rfl
  have hpos : 0 < dot v v := by rw [hv]; exact add_pos_of_pos_of_nonneg hd (dot_self_nonneg _)
  have hne : v ≠ 0 := fun h => hpos.ne' ((dot_self_eq_zero v).mpr h)
  have hp := inv_pos.mpr (hat_pos hne)
  have hh : Strict (hat v) := by
    intro x
    rw [hat,lin_smul]
    exact mul_ne_zero hp.ne' (hf x)
  have hcap : mass k^2 ≤ dot (hat v) (vec k)^2 * (mass k + 0.714^2) := by
    rw [hat_dot,hs,mul_pow,inv_pow,sq_sqrt hpos.le,inv_mul_eq_div,div_mul_eq_mul_div,
      le_div_iff₀ hpos,hv]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hw) (sq_nonneg _)
  have h := flat_cap hk hd he (hat_self hne) hh (by rw [hat_dot,hs]; exact mul_pos hp hd) hcap
  rwa [hat, W_smul v hp] at h
end
end Gap.Halfspace.Two

section
open Halfspace.Two.Table
namespace Gap.Halfspace.Two.Table
open Real Finset
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {row : ContactRow} {r : ℝ}
theorem finite (win : Profiles) (hd : 0 < mass k) (he : (∑ i, k i) % 2 = 0)
    (hr : 0 ≤ r) (hw : row ∈ contacts1 ++ contacts2)
    (hk : Matches k row) (hs : r ≤ (row.milli:ℝ)/1000) : Stable k r := by
  have hv := List.all_eq_true.mp contacts row hw
  rw [valid,decide_eq_true_eq] at hv
  obtain ⟨hb,h1,h2,h3,h4,h5⟩ := hk
  obtain ⟨e3,e4,e5,hr'⟩ := hv
  have hmax (i : Fin n) : |k i| ≤ 2 := by
    have := absent (h3.trans e3) i
    have := absent (h4.trans e4) i
    have := absent (h5.trans e5) i
    specialize hb i
    rw [← Int.natCast_natAbs]
    omega
  by_cases hz : row.n2 = 0
  · rw [ite_eq_left hz] at hr'
    have hf : flat k := by
      intro i
      have := absent (h2.trans hz) i
      specialize hmax i
      rw [← Int.natCast_natAbs] at hmax ⊢
      omega
    have hu : (row.milli:ℝ) ≤ 714 := by exact_mod_cast hr'
    exact (flat_stable k hd he hf).mono hr (by linarith)
  rw [ite_eq_right hz] at hr'
  have hu : (row.milli:ℝ) ≤ milli row.n2 row.n1 := by exact_mod_cast hr'
  have hle : r ≤ radius row.n2 row.n1 := by unfold radius; linarith
  apply reduce_two_at hr (hle.trans (at_most _ _)) hd he hmax
  obtain ⟨h,m,hh,hm,hev,_⟩ := split_two hmax he
  rw [hm] at hev
  rw [show count k 1 = row.n1 from (count_eq k 1).trans h1] at hev ⊢
  rw [show count k 2 = row.n2 from (count_eq k 2).trans h2]
  exact fun hh' hm' => ⟨win _ _ hh' hm' hev,hle⟩
theorem large (win : Profiles) (hd : 162 ≤ mass k) (he : (∑ i, k i) % 2 = 0)
    (hk : ∀ i, |k i| ≤ 2) (hr : 0 ≤ r) (hs : r ≤ 0.7) : Stable k r := by
  apply reduce_two_at hr hs (by linarith) he hk
  obtain ⟨h,m,hh,hm,hev,_,heq,_⟩ := split_two hk he
  rw [← hh,← hm]
  have hn : 162 ≤ 4*h+m := by rw [heq] at hd; exact_mod_cast hd
  have ht : milli h m = 700 := by unfold milli; split_ifs <;> omega
  intro hp hm'
  refine ⟨win h m hp hm' hev,?_⟩
  rw [radius,ht]
  norm_num
  linarith
end
end Gap.Halfspace.Two.Table
end

