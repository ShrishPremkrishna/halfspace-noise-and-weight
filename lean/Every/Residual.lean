import Every.Triangle
import Every.Sparse

/-! Test the mixed Gram form on the row after subtracting part of its linear projection. -/
noncomputable section
namespace Regular.Noise.Every
open Third Finset Real
variable {n : ℕ}

def mark (x : Bool × Bool) : Fin 3 := if x.2 then (if x.1 then 1 else 2) else 0
def site (q : ℝ) (x : Bool × Bool) := (if x.2 then q^2 else 1-q^2) / 2

lemma mean_pair (a : Fin n → ℝ) (q : ℝ) (g : Cube n → ℝ) :
    Ex (fun x => g x * meanSign a q x) =
    pair (gram (weights (q^2)) binary (ternary (q^2))) g (sparse a) := by
  have he (x z) : (∑ j, if Prod.fst j = x ∧ mark j = z then site q j else 0) =
      gram (weights (q^2)) binary (ternary (q^2)) x z := by
    cases x <;> fin_cases z <;>
      norm_num [site,mark,gram,weights,binary,ternary,Third.val,sg,Fin.sum_univ_succ,
        Fintype.sum_prod_type,Fintype.sum_bool] <;> ring
  rw [← push _ _ _ _ he]
  let e := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Bool) (fun _ => Bool)
  rw [avg, ← e.symm.sum_comp, Fintype.sum_prod_type, Ex, sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [meanSign, mul_sum, sum_div]
  refine sum_congr rfl fun I _ => ?_
  have hs : sparse a (mark ∘ e.symm (x,I)) = maskSign a I x := by
    apply congrArg Real.sign
    refine sum_congr rfl fun i _ => ?_
    change a i * Third.val (mark (x i,I i)) = _
    cases hi : I i <;> cases hx : x i <;> norm_num [maskVec,hi,hx,mark,sg,Third.val]
  rw [hs, show Prod.fst ∘ e.symm (x,I) = x from rfl]
  have hw : (∏ i, site q (e.symm (x,I) i)) = maskWeight q I / 2^n := by
    change (∏ i, (if I i then q^2 else 1-q^2)/2) = _
    rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin]; rfl
  rw [hw]; ring

lemma arbitrary_test (a : Fin n → ℝ) (g : Cube n → ℝ) {q : ℝ} (hq : q^2 ≤ 1/2) :
    Ex (fun x => g x * meanSign a q x)^2 ≤
      (2*q^2*first g + (2*q^2)^3*(energy g-first g))/3 := by
  rw [mean_pair, ← mixed_odd]
  have h := gram_cs (sq_nonneg q) hq (oddPart g) a
  rw [gram_stab] at h
  have hn : 0 ≤ stab (2*q^2) (oddPart g) := sum_nonneg fun _ _ => by positivity
  refine h.trans ((mul_le_mul_of_nonneg_left (sparse_triangle (sq_nonneg q) hq a) hn).trans ?_)
  linarith only [odd_stability (t := 2*q^2) g (by positivity) (by linarith)]

def proj (g : Cube n → ℝ) (i : Fin n) := coeff g {i}
def resid (g : Cube n → ℝ) (b : ℝ) (x : Cube n) := g x - b * lin (proj g) x

lemma dot_proj (g : Cube n → ℝ) : dot (proj g) (proj g) = first g := dot_self_eq _

lemma first_resid (g : Cube n → ℝ) (b : ℝ) :
    first (resid g b) = (1-b)^2 * first g := by
  have e (i : Fin n) : Ex (fun x => lin (proj g) x * sg (x i)) = coeff g {i} := by
    have he : ∀ x : Cube n, sg (x i) = lin (Pi.single i 1) x := by
      intro x; simp [lin,Pi.single_apply]
    simp only [he,Ex_lin_mul]
    simp [dot,Pi.single_apply,proj]
  rw [first,first,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [coeff_single]
  simp only [resid, sub_mul, mul_assoc, Ex_sub, Ex_mul_left, e, ← coeff_single]
  ring

lemma energy_resid (g : Cube n → ℝ) (b : ℝ) :
    energy (resid g b) = energy g + ((1-b)^2-1) * first g := by
  have e (x) : oddPart (resid g b) x ^ 2 = oddPart g x ^ 2 -
      2*b*(oddPart g x * lin (proj g) x) + b^2 * lin (proj g) x ^ 2 := by
    simp only [oddPart,resid,lin_neg]
    ring
  have he : Ex (fun x => oddPart g x * lin (proj g) x) = first g := by
    rw [← odd_test g _ (lin_neg _), Ex_mul_lin, ← dot_proj]
    exact congrArg (dot (proj g)) (funext fun i => (coeff_single g i).symm)
  rw [energy, Ex_congr e, Ex_add, Ex_sub, Ex_mul_left, Ex_mul_left, Ex_sq, dot_proj, he]
  unfold energy
  ring

lemma proj_test (a : Fin n → ℝ) (g : Cube n → ℝ) {q : ℝ}
    (hq : 0 < q) (hq' : q^2 ≤ 1/3) :
    Ex (fun x => lin (proj g) x * meanSign a q x) ≤ q * (k0 * √(first g)) := by
  have h := singleton_bound a (proj g) hq hq'
  rw [dot_proj] at h
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h hq.le)
  rw [Ex_congr (fun x => mul_comm (lin (proj g) x) (meanSign a q x)), Ex_mul_lin, dot,dot,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [maskDir, coeff_single]
  field_simp

theorem residual_bounds (a : Fin n → ℝ) (s b : ℝ) (hs : ∀ x, lin a x ≠ s)
    {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1/2) (hb : 0 ≤ b) :
    let g := row a s
    ∃ y : ℝ, y^2 ≤ 2/3*((1-b)^2*first g + 4*q^4*(energy g-first g)) ∧
      1-stab (1-2*q^2) g ≤ 2*q*(y+b*(k0 * √(first g))) := by
  intro g
  let H := Ex (fun x => resid g b x * meanSign a q x)
  refine ⟨H/q, ?_, ?_⟩
  · have h := arbitrary_test a (resid g b) (q := q) (by nlinarith)
    rw [energy_resid, first_resid] at h
    rw [div_pow, div_le_iff₀ (by positivity : 0 < q^2)]
    unfold H
    linarith only [h]
  have he : Ex (fun x => g x * meanSign a q x) =
      H + b * Ex (fun x => lin (proj g) x * meanSign a q x) := by
    simp only [H, resid, sub_mul, mul_assoc, Ex_sub, Ex_mul_left]
    ring
  have h : 1-stab (1-2*q^2) g = 2*Ex (fun x => g x * meanSign a q x) :=
    end_disagreement a s q hs
  rw [h,he,mul_add (2*q),mul_assoc 2 q (H/q), mul_div_cancel₀ _ hq.ne']
  linarith only [mul_le_mul_of_nonneg_left (proj_test a g hq (by nlinarith)) hb]

end Regular.Noise.Every
