import RegNoise.AssembleHomogeneous

/-! Explicit bounds for the Gaussian derivatives and the interpolation
in the regular halfspace theorem. -/
noncomputable section
namespace Near
open Real Regular Regular.Noise
open scoped Polynomial

lemma monomial_phi (x : ℝ) (k : ℕ) (hk : k ≤ 6) :
    |x ^ k * phi x| ≤ 50 := by
  have he := pow_div_factorial_le_exp (x^2/2) (by positivity) 3
  norm_num [Nat.factorial] at he
  have hx : |x|^k ≤ 50 * exp (x^2/2) := by
    rcases le_total |x| 1 with h|h
    · have hp := pow_le_one₀ (abs_nonneg _) h (n := k)
      linarith [one_le_exp (by positivity : (0:ℝ) ≤ x^2/2)]
    · have hp := pow_le_pow_right₀ h hk
      rw [show |x|^6 = x^6 by rw [show (6:ℕ) = 2*3 by decide, pow_mul, sq_abs, pow_mul]] at hp
      linarith [exp_pos (x^2/2)]
  rw [abs_mul, abs_pow, abs_of_pos (phi_pos _), phi, neg_div, exp_neg, ← mul_assoc,
    ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  exact (mul_le_of_le_one_right (by positivity) (by linarith [k0_le_one] : k0/2 ≤ 1)).trans hx

lemma gd_five (x : ℝ) :
    gd 5 x = (-x^5 + 10*x^3 - 15*x) * phi x := by
  simp [gd, gp]; left; ring

lemma gd_six (x : ℝ) :
    gd 6 x = (x^6 - 15*x^4 + 45*x^2 - 15) * phi x := by
  simp [gd, gp]; left; ring

lemma gauss_bound (k : ℕ) (hk : k ≤ 6) (x : ℝ) :
    |gd k x| ≤ 4000 := by
  have h0 := abs_le.mp (monomial_phi x 0 (by decide))
  have h1 := abs_le.mp (monomial_phi x 1 (by decide))
  have h2 := abs_le.mp (monomial_phi x 2 (by decide))
  have h3 := abs_le.mp (monomial_phi x 3 (by decide))
  have h4 := abs_le.mp (monomial_phi x 4 (by decide))
  have h5 := abs_le.mp (monomial_phi x 5 (by decide))
  have h6 := abs_le.mp (monomial_phi x 6 (by decide))
  simp only [pow_zero, one_mul, pow_one] at h0 h1
  interval_cases k <;>
    simp only [gd_zero, gd_one, gd_two, gd_three, gd_four, gd_five, gd_six, He4, abs_le] <;>
    constructor <;> linarith

theorem jets {v : ℝ} (hv : 0 ≤ v) (hv' : v^2 ≤ 3/5) : JetBound (10^7) v := by
  refine ⟨by norm_num, hv, by nlinarith, ?_⟩
  rintro s x (_|n) hj hj'
  · omega
  have hd : 1/2 ≤ √(1-v^2) := (le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hs : 0 ≤ slope v := div_nonneg hv (sqrt_nonneg _)
  have hu : slope v ≤ 2*v := by
    rw [Regular.Noise.slope, div_le_iff₀ (by linarith : 0 < √(1-v^2))]
    nlinarith
  have hp : (2:ℝ)^(n+1) ≤ 2^7 := pow_le_pow_right₀ (by norm_num) hj'
  rw [H_iter, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * slope v ^ (n+1))]
  calc
    _ ≤ 2 * (2*v)^(n+1) * 4000 := by
      gcongr
      exact gauss_bound n (by omega) _
    _ ≤ 10^7 * v^(n+1) := by
      rw [mul_pow]
      linarith only [mul_le_mul_of_nonneg_right hp (show 0 ≤ v^(n+1) by positivity),
        show 0 ≤ v^(n+1) by positivity]

theorem heat_bound {t : ℝ} (ht : 0 ≤ t) (ht' : t^2 ≤ 3/5) : HeatBound t (10^7) := by
  intro j hj hj' b s z hs
  obtain ⟨hpos, hd⟩ := heatDen_lower (show t^2 < 1 by linarith) hs
  let y := (b+t*z) / heatDen t s
  have hu := (jets ht ht').jet (-(y * √(1-t^2))) 0 j hj hj'
  simp only [H_spatial, mul_zero, zero_sub, neg_neg, mul_div_cancel_right₀ _ hpos.ne', abs_mul,
      abs_pow, abs_of_nonneg (div_nonneg ht hpos.le)] at hu
  rw [heat, abs_mul, abs_pow, abs_of_nonneg (div_nonneg ht (hpos.trans_le hd).le)]
  exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (div_nonneg ht (hpos.trans_le hd).le)
    (div_le_div_of_nonneg_left ht hpos hd) _) (abs_nonneg _)) hu

end Near
