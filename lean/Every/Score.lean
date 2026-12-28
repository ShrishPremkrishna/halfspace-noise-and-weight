import Every.Row

/-! The odd row has a projection onto the external score. -/
noncomputable section
namespace Regular.Noise.Every
open Real Finset
variable {n : ℕ}

def row (a : Fin n → ℝ) (s : ℝ) (x : Cube n) := Real.sign (lin a x - s)

lemma row_cases (a : Fin n → ℝ) (s : ℝ) (hs : ∀ x, lin a x ≠ s) (x : Cube n) :
    let g := row a s
    (g x + g (neg x)) / 2 = (if 0 ≤ s then -1 else 1) * (1 - oddPart g x ^ 2) ∧
    |s| * oddPart g x ^ 2 ≤ oddPart g x * lin a x ∧
    s^2 * oddPart g x ^ 2 ≤ lin a x ^ 2 := by
  have ht := hs (neg x)
  rw [lin_neg] at ht
  simp only [oddPart, row, lin_neg]
  rcases lt_or_gt_of_ne (hs x) with h | h <;> rcases lt_or_gt_of_ne ht with p | p
  · rw [sign_of_neg (sub_neg.mpr h), sign_of_neg (sub_neg.mpr p),
      ite_eq_left (show 0 ≤ s by linarith)]
    norm_num [sq_nonneg]
  · rw [sign_of_neg (sub_neg.mpr h), sign_of_pos (sub_pos.mpr p)]
    have ha : |s| ≤ -lin a x := abs_le.mpr ⟨by linarith, by linarith⟩
    have hb := sq_le_sq.mpr (ha.trans (neg_le_abs _))
    constructor
    · ring
    constructor <;> linarith
  · rw [sign_of_pos (sub_pos.mpr h), sign_of_neg (sub_neg.mpr p)]
    have ha : |s| ≤ lin a x := abs_le.mpr ⟨by linarith, by linarith⟩
    have hb := sq_le_sq.mpr (ha.trans (le_abs_self _))
    constructor
    · ring
    constructor <;> linarith
  · rw [sign_of_pos (sub_pos.mpr h), sign_of_pos (sub_pos.mpr p),
      ite_eq_right (show ¬ 0 ≤ s by linarith)]
    norm_num [sq_nonneg]

lemma row_bounds (a : Fin n → ℝ) (s : ℝ) (hs : ∀ x, lin a x ≠ s) :
    let g := row a s
    (Ex g)^2 = (1-energy g)^2 ∧
    s^2 * (energy g)^2 ≤ dot a a * first g ∧
    s^2 * energy g ≤ dot a a := by
  intro g
  have h := Ex_congr (fun x => (row_cases a s hs x).1)
  rw [Ex_div, Ex_add, Ex_equiv neg (row a s), Ex_mul_left, Ex_sub, Ex_const] at h
  have h' : Ex g = (if 0 ≤ s then -1 else 1) * (1-energy g) := by
    change (Ex g + Ex g) / 2 = (if 0 ≤ s then -1 else 1) * (1-energy g) at h
    linarith
  refine ⟨by rw [h']; split <;> ring, ?_, ?_⟩
  · have e := Ex_mono (fun x => (row_cases a s hs x).2.1)
    rw [Ex_mul_left, ← odd_test g (lin a) (lin_neg a), Ex_mul_lin] at e
    have he : |s| * energy g ≤ dot a (fun i => coeff g {i}) := by
      simp only [coeff_single]; exact e
    have hy := (pow_le_pow_left₀ (mul_nonneg (abs_nonneg s) (energy_nn g)) he 2).trans
      (dot_cs a (fun i => coeff g {i}))
    rw [mul_pow, sq_abs, dot_self_eq (fun i => coeff g {i})] at hy
    exact hy
  · have e := Ex_mono (fun x => (row_cases a s hs x).2.2)
    rw [Ex_mul_left, Ex_sq] at e
    exact e

theorem row_ratio (a : Fin n → ℝ) (s : ℝ) (hs : ∀ x, lin a x ≠ s)
    {c : ℝ} (hc : c * dot a a ≤ s^2) :
    let g := row a s
    c * energy g ≤ 1 ∧ c * (energy g)^2 ≤ first g := by
  intro g
  have hb := row_bounds a s hs
  change (Ex g)^2 = (1-energy g)^2 ∧ s^2 * (energy g)^2 ≤ dot a a * first g ∧ s^2 * energy g ≤ dot a a at hb
  rcases (dot_self_nonneg a).eq_or_lt with h|h
  · have hn : s ≠ 0 := by
      intro hn
      exact hs (fun _ => true) (by simp [(dot_self_eq_zero a).mp h.symm, hn])
    have hp := sq_pos_of_ne_zero hn
    have he : energy g = 0 := le_antisymm
      (nonpos_of_mul_nonpos_right (hb.2.2.trans h.ge) hp) (energy_nn g)
    simp [he, first_nn]
  constructor
  · apply le_of_mul_le_mul_right _ h
    linarith only [mul_le_mul_of_nonneg_right hc (energy_nn g), hb.2.2]
  · apply le_of_mul_le_mul_right _ h
    linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg (energy g)), hb.2.1]

end Regular.Noise.Every
