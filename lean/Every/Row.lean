import RegNoise.NearWalsh
import RegNoise.KernelLift

/-! Two lower bounds on the stability of an odd lift. -/
noncomputable section
namespace Regular.Noise.Every
open Real Finset
variable {n : ℕ}

def oddPart (g : Cube n → ℝ) (x : Cube n) := (g x - g (neg x)) / 2
def energy (g : Cube n → ℝ) := Ex fun x => oddPart g x ^ 2
def first (g : Cube n → ℝ) := ∑ i : Fin n, coeff g {i} ^ 2

lemma first_nn (g : Cube n → ℝ) : 0 ≤ first g := sum_nonneg fun _ _ => sq_nonneg _
lemma energy_nn (g : Cube n → ℝ) : 0 ≤ energy g := Ex_nonneg fun _ => sq_nonneg _

lemma linear_bound (g : Cube n → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (Ex g) ^ 2 + r * first g ≤ stab r g := by
  rw [stab, sum_sets]
  have h : coeff g ∅ = Ex g := by simp [coeff, walsh]
  simp only [h, card_empty, pow_zero, one_mul, card_singleton, pow_one, ← mul_sum, first]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity)

lemma lift_linear (g : Cube n → ℝ) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    r * ((Ex g) ^ 2 + first g) ≤ stab r (lift g) := by
  rw [stab_lift, stab, stab, mul_sum, mul_sum, ← sum_sub_distrib, sum_sets]
  have h : coeff g ∅ = Ex g := by simp [coeff, walsh]
  have he (i : Fin n) :
      (1+r)/2 * (r^({i} : Finset (Fin n)).card * coeff g {i}^2) -
      (1-r)/2 * ((-r)^({i} : Finset (Fin n)).card * coeff g {i}^2) =
      r * coeff g {i}^2 := by rw [card_singleton]; ring
  simp only [he, h, card_empty, pow_zero, one_mul, ← mul_sum, first]
  refine le_add_of_le_of_nonneg (by linarith) (sum_nonneg fun A _ => ?_)
  have ht := le_abs_self ((-r)^A.card)
  rw [abs_pow, abs_neg, abs_of_nonneg hr] at ht
  have hq : 0 ≤ r^A.card := by positivity
  have hp := mul_le_mul_of_nonneg_left ht (show 0 ≤ (1-r)/2 by linarith)
  nlinarith only [mul_le_mul_of_nonneg_right hp (sq_nonneg (coeff g A)),
    mul_nonneg (mul_nonneg hr hq) (sq_nonneg (coeff g A))]

lemma lift_gain (g : Cube n → ℝ) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    r * (stab r g + (1-r) * first g) ≤ stab r (lift g) := by
  have h : 2*r*first g ≤ stab r g - stab (-r) g := by
    rw [stab, stab, ← sum_sub_distrib, sum_sets]
    simp only [card_empty, pow_zero, sub_self, zero_add, card_singleton, pow_one,
      neg_mul, sub_neg_eq_add, ← two_mul, ← mul_sum, first]
    refine le_add_of_le_of_nonneg (by linarith) (sum_nonneg fun A _ => ?_)
    have ht := le_abs_self ((-r)^A.card)
    rw [abs_pow, abs_neg, abs_of_nonneg hr] at ht
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right ht (sq_nonneg _))
  rw [stab_lift]
  linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hr')]

lemma mask_energy (a : Fin n → ℝ) {q : ℝ} (hq : q^2 ≤ 1) :
    Ex (fun x => meanSign a q x ^ 2) ≤ q^2 := by
  have he : coeff (meanSign a q) ∅ = 0 := by simp [coeff_mean, coeff_mask_empty]
  have h := mean_tail a hq 1 (univ.erase ∅) (fun A hA =>
    Nat.one_le_iff_ne_zero.mpr (card_ne_zero.mpr (ne_empty_iff_nonempty.mp (ne_of_mem_erase hA))))
  rw [pow_one] at h
  simp only [sq, parseval]
  rw [← add_sum_erase _ _ (mem_univ ∅), he, zero_mul, zero_add]
  simpa only [sq] using h

lemma odd_test (g u : Cube n → ℝ) (hu : ∀ x, u (neg x) = -u x) :
    Ex (fun x => g x * u x) = Ex (fun x => oddPart g x * u x) := by
  have e := Ex_equiv neg (fun x => g x * u x)
  simp only [hu, mul_neg, Ex_neg] at e
  simp only [oddPart, div_mul_eq_mul_div, sub_mul, Ex_div, Ex_sub]
  linarith

lemma noise_loss (a : Fin n → ℝ) (s : ℝ) (hs : ∀ x, lin a x ≠ s)
    {q : ℝ} (hq : 0 ≤ q) (hq' : q^2 ≤ 1) :
    let g := fun x => Real.sign (lin a x - s)
    1 - 2*q*√(energy g) ≤ stab (1-2*q^2) g := by
  intro g
  have ho (x) : meanSign a q (neg x) = -meanSign a q x := by
    simp [meanSign, maskSign, lin_neg, Real.sign_neg]
  have h : 1 - stab (1-2*q^2) g = 2 * Ex (fun x => g x * meanSign a q x) :=
    end_disagreement a s q hs
  rw [odd_test g _ ho] at h
  have hc := (Ex_cs (oddPart g) (meanSign a q)).trans
    (mul_le_mul_of_nonneg_left (mask_energy a hq') (energy_nn g))
  have ht : Ex (fun x => oddPart g x * meanSign a q x) ≤ q*√(energy g) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, sq_sqrt (energy_nn g), mul_comm]
    exact hc
  linarith

end Regular.Noise.Every
