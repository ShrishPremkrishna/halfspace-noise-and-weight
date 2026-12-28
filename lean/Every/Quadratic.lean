import Every.Score
import RegHalf.Szarek

/-! An external test supported in Walsh degrees 2 and 3 after removal of its mean. -/
noncomputable section
namespace Regular.Noise.Every
open Real Finset
variable {n : ℕ}

def band (n : ℕ) := univ.filter (fun A : Finset (Fin n) => 2 ≤ A.card ∧ A.card ≤ 3)
def middle (g : Cube n → ℝ) := ∑ A ∈ band n, coeff g A ^ 2
def squareScore (a : Fin n → ℝ) (x : Cube n) := (lin a x)^2

lemma band_projection (a : Fin n → ℝ) (g : Cube n → ℝ) :
    Ex (fun x => g x * squareScore a x) = Ex g * dot a a +
      ∑ A ∈ band n, coeff g A * coeff (squareScore a) A := by
  have e (i : Fin n) : coeff (squareScore a) {i} = 0 := by
    have h := Ex_equiv neg (fun x => squareScore a x * sg (x i))
    simp only [squareScore, lin_neg, neg_sq, sg_neg, mul_neg, Ex_neg] at h
    rw [coeff_single]; unfold squareScore; linarith
  have z : coeff (squareScore a) ∅ = dot a a := by
    simp [squareScore, coeff, walsh, Ex_sq]
  rw [parseval, sum_sets, z, show coeff g ∅ = Ex g by simp [coeff,walsh]]
  simp only [e, mul_zero, sum_const_zero, add_zero]
  congr 1
  symm
  apply sum_subset
  · exact fun A h => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2.1⟩
  intro A hA he
  have hc : 4 ≤ A.card := by
    have h := (mem_filter.mp hA).2
    simp [band, h] at he
    omega
  exact mul_eq_zero_of_right _ (Ex_sq_prod A hc a)

lemma band_bound (a : Fin n → ℝ) :
    middle (squareScore a) ≤ 2 * dot a a ^ 2 := by
  have h := band_projection a (squareScore a)
  have e (x) : squareScore a x * squareScore a x = lin a x ^ 4 := by unfold squareScore; ring
  rw [Ex_congr e, Ex_four, show Ex (squareScore a) = dot a a from Ex_sq a] at h
  simp only [← sq] at h
  unfold middle
  linarith only [h, show 0 ≤ ∑ i, a i ^ 4 from sum_nonneg fun _ _ => by positivity]

lemma covariance_bound (a : Fin n → ℝ) (g : Cube n → ℝ) :
    (Ex (fun x => g x * squareScore a x) - Ex g * dot a a)^2 ≤
      middle g * (2 * dot a a ^ 2) := by
  rw [band_projection, add_sub_cancel_left]
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  exact mul_le_mul_of_nonneg_left (band_bound a) (sum_nonneg fun _ _ => sq_nonneg _)

lemma outside_sq (a : Fin n → ℝ) (s : ℝ) (hs : ∀ x, lin a x ≠ s) :
    let g := row a s
    s^2 * energy g ≤ Ex (fun x => oddPart g x ^ 2 * squareScore a x) := by
  intro g
  rw [energy, ← Ex_mul_left]
  refine Ex_mono fun x => ?_
  have h : oddPart g x ^ 2 = 0 ∨ oddPart g x ^ 2 = 1 := by
    have hh (y) : g y = 1 ∨ g y = -1 := by
      rcases lt_or_gt_of_ne (hs y) with l|l
      · exact Or.inr (sign_of_neg (sub_neg.mpr l))
      · exact Or.inl (sign_of_pos (sub_pos.mpr l))
    rw [oddPart]
    rcases hh x with e|e <;> rcases hh (neg x) with f|f <;> norm_num [e,f]
  rcases h with h|h
  · rw [h]; simp
  rw [h, one_mul]
  exact (show s^2 * 1 ≤ lin a x ^ 2 from by rw [← h]; exact (row_cases a s hs x).2.2)

lemma middle_ratio (a : Fin n → ℝ) (s : ℝ) (hs : ∀ x, lin a x ≠ s)
    {b : ℝ} (hb : 0 ≤ b) (hm : (1+b) * dot a a ≤ s^2) :
    let g := row a s
    b^2 * energy g ^ 2 / 2 ≤ middle g := by
  intro g
  have hd : 0 ≤ middle g := sum_nonneg fun _ _ => sq_nonneg _
  rcases (dot_self_nonneg a).eq_or_lt with h|h
  · have hn : s ≠ 0 := by
      intro hn
      exact hs (fun _ => true) (by simp [(dot_self_eq_zero a).mp h.symm, hn])
    have he : energy g = 0 := le_antisymm
      (nonpos_of_mul_nonpos_right ((row_bounds a s hs).2.2.trans h.ge)
        (sq_pos_of_ne_zero hn)) (energy_nn g)
    simpa [he] using hd
  let c : ℝ := if 0 ≤ s then -1 else 1
  have me : Ex g = c * (1-energy g) := by
    have e := Ex_congr (fun x => (row_cases a s hs x).1)
    rw [Ex_div, Ex_add, Ex_equiv neg (row a s), Ex_mul_left, Ex_sub, Ex_const] at e
    change (Ex g + Ex g)/2 = c * (1-energy g) at e
    linarith
  have e := Ex_congr (fun x => congrArg (· * squareScore a x) (row_cases a s hs x).1)
  have en : Ex (fun x => g (neg x) * squareScore a x) = Ex (fun x => g x * squareScore a x) := by
    simpa only [squareScore, lin_neg, neg_sq] using Ex_equiv neg (fun x => g x * squareScore a x)
  change Ex (fun x => (g x + g (neg x))/2 * squareScore a x) =
    Ex (fun x => c*(1-oddPart g x ^ 2)*squareScore a x) at e
  simp only [div_mul_eq_mul_div, add_mul, Ex_div, Ex_add, en, mul_assoc, sub_mul, one_mul,
    Ex_mul_left, Ex_sub] at e
  rw [show Ex (squareScore a) = dot a a from Ex_sq a] at e
  have eq : Ex (fun x => g x * squareScore a x) - Ex g * dot a a =
      -c * (Ex (fun x => oddPart g x ^ 2 * squareScore a x) - dot a a * energy g) := by
    rw [me]; linarith only [e]
  have hq := covariance_bound a g
  rw [eq, mul_pow, neg_sq, show c^2 = 1 by unfold c; split <;> norm_num, one_mul] at hq
  have he : b * (dot a a * energy g) ≤
      Ex (fun x => oddPart g x ^ 2 * squareScore a x) - dot a a * energy g := by
    have ho : s^2 * energy g ≤ Ex (fun x => oddPart g x ^ 2 * squareScore a x) :=
      outside_sq a s hs
    linarith only [ho, mul_le_mul_of_nonneg_right hm (energy_nn g)]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos h)
  linarith only [(pow_le_pow_left₀ (mul_nonneg hb (mul_nonneg h.le (energy_nn g))) he 2).trans hq]

end Regular.Noise.Every
