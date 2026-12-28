import Near.Jets
import Near.Frequency

/-! Separate the low-order and high-order constants for the smooth comparison. -/
noncomputable section
namespace Near
open Real Regular Regular.Noise
variable {v : ℝ}

lemma density_even (x : ℝ) (n : ℕ) :
    |x^(2*n) * phi x| ≤ (2:ℝ)^n * (n.factorial : ℝ) / 2 := by
  have h := pow_div_factorial_le_exp (x^2/2) (by positivity) n
  rw [div_pow,div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)] at h
  rw [abs_mul, abs_pow, pow_mul, sq_abs, abs_of_pos (phi_pos _), phi, neg_div,
    exp_neg, ← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  have hk := mul_le_mul_of_nonneg_left k0_le_one
    (show 0 ≤ (x^2)^n by positivity)
  linarith only [h,hk]

lemma density_mid (x : ℝ) (n : ℕ) :
    2 * |x^(2*n+1) * phi x| ≤ |x^(2*n) * phi x| + |x^(2*(n+1)) * phi x| := by
  simp only [abs_mul, abs_pow, abs_of_pos (phi_pos _)]
  rw [show 2*(n+1) = 2*n+2 by omega,pow_add _ _ 2,pow_succ]
  linarith only [mul_nonneg (mul_nonneg (show 0 ≤ |x|^(2*n) by positivity)
    (sq_nonneg (|x|-1))) (phi_pos x).le]

def gdCap (n : ℕ) : ℝ := if n ≤ 2 then 2 else if n ≤ 4 then 12 else if n ≤ 6 then 150 else 750

lemma gd_seven (x : ℝ) :
    gd 7 x = (-x^7 + 21*x^5 - 105*x^3 + 105*x) * phi x := by
  simp [gd, gp]; left; ring

set_option maxHeartbeats 1000000 in
lemma density_jet {k : ℕ} (hk : k ≤ 7) (x : ℝ) : |gd k x| ≤ gdCap k := by
  have h0 := density_even x 0
  have h2 := density_even x 1
  have h4 := density_even x 2
  have h6 := density_even x 3
  have h8 := density_even x 4
  have d7 := density_mid x 3
  have d1 := density_mid x 0
  have d3' := density_mid x 1
  have d5 := density_mid x 2
  norm_num only [Nat.factorial,pow_zero,one_mul,pow_one] at h0 h2 h4 h6 h8 d1 d3' d5 d7
  have h1 := abs_le.mp (show |x * phi x| ≤ 3/4 by linarith)
  have h3 := abs_le.mp (show |x^3 * phi x| ≤ 5/2 by linarith)
  have h5 := abs_le.mp (show |x^5 * phi x| ≤ 14 by linarith)
  have h7 := abs_le.mp (show |x^7 * phi x| ≤ 108 by linarith)
  rw [abs_le] at h0 h2 h4 h6
  interval_cases k <;>
    simp only [gd_zero,gd_one,gd_two,gd_three,gd_four,gd_five,gd_six,gd_seven,He4,abs_le] <;>
    norm_num only [gdCap, ite_true, ite_false] <;> constructor <;> linarith

lemma v_den (hv : 0 ≤ v) (hv' : v ≤ 3/4) : 5/8 ≤ √(1-v^2) :=
  (le_sqrt (by norm_num) (by nlinarith)).mpr (by nlinarith)

lemma cap_H (hv : 0 ≤ v) (hv' : v ≤ 3/4) {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 8)
    (w x : ℝ) : |iteratedDeriv j (H v w) x| ≤ (if j ≤ 7 then 8 else 10) * gdCap (j-1) := by
  cases j with
  | zero => omega
  | succ k =>
    have hs : 0 ≤ Regular.Noise.slope v := div_nonneg hv (sqrt_nonneg _)
    have hu : Regular.Noise.slope v ≤ 6/5 := by
      have hd := v_den hv hv'
      rw [Regular.Noise.slope, div_le_iff₀ (by linarith : 0 < √(1-v^2))]
      linarith
    have hp : 2 * Regular.Noise.slope v ^ (k+1) ≤ if k+1 ≤ 7 then 8 else 10 := by
      split
      · rename_i h
        have he := (pow_le_pow_left₀ hs hu (k+1)).trans
          (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 6/5) h)
        linarith
      · have he := (pow_le_pow_left₀ hs hu (k+1)).trans
          (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 6/5) hj')
        linarith
    rw [H_iter, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Regular.Noise.slope v ^ (k+1))]
    exact mul_le_mul hp (density_jet (k := k) (by omega) _) (abs_nonneg _)
      (by split <;> norm_num)

abbrev jet (v : ℝ) (j : ℕ) := iteratedDeriv j (H v 0)
lemma jet_d (v : ℝ) (j : ℕ) (x : ℝ) :
    HasDerivAt (jet v j) (jet v (j+1) x) x := H_iter_deriv _ _ _ _

lemma jet3 (hv : 0 ≤ v) (hv' : v ≤ 3/4) (j : ℕ) (hj : j ≤ 3) (x : ℝ) :
    |jet v j x| ≤ 16 := by
  rcases Nat.eq_zero_or_pos j with h|h
  · subst j; exact (H_bound v 0 x).trans (by norm_num)
  exact (cap_H hv hv' h (by omega) 0 x).trans (by
    rw [ite_eq_left (by omega : j ≤ 7),gdCap,ite_eq_left (by omega : j-1 ≤ 2)]; norm_num)

lemma jet5 (hv : 0 ≤ v) (hv' : v ≤ 3/4) (j : ℕ) (hj : j ≤ 5) (x : ℝ) :
    |jet v j x| ≤ 100 := by
  rcases Nat.eq_zero_or_pos j with h|h
  · subst j; exact (H_bound v 0 x).trans (by norm_num)
  exact (cap_H hv hv' h (by omega) 0 x).trans (by
    rw [ite_eq_left (by omega : j ≤ 7),gdCap,ite_eq_left (by omega : j-1 ≤ 4)]
    split <;> norm_num)

lemma jet7 (hv : 0 ≤ v) (hv' : v ≤ 3/4) (j : ℕ) (hj : j ≤ 7) (x : ℝ) :
    |jet v j x| ≤ 1200 := by
  rcases Nat.eq_zero_or_pos j with h|h
  · subst j; exact (H_bound v 0 x).trans (by norm_num)
  exact (cap_H hv hv' h (by omega) 0 x).trans (by
    rw [ite_eq_left hj,gdCap,ite_eq_left (by omega : j-1 ≤ 6)]; split_ifs <;> norm_num)

lemma heat_small (hv : 0 ≤ v) (hv' : v ≤ 3/4) (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 8)
    (b s z : ℝ) (hs : |s| ≤ 1) : |heat j v b s z| ≤ (if j ≤ 7 then 8 else 10) * gdCap (j-1) := by
  obtain ⟨hp,hd⟩ := heatDen_lower (show v^2 < 1 by nlinarith) hs
  let y := (b+v*z) / heatDen v s
  have hu := cap_H hv hv' hj hj' (-(y * √(1-v^2))) 0
  simp only [H_spatial, mul_zero, zero_sub, neg_neg, mul_div_cancel_right₀ _ hp.ne', abs_mul,
      abs_pow, abs_of_nonneg (div_nonneg hv hp.le)] at hu
  rw [heat, abs_mul, abs_pow, abs_of_nonneg (div_nonneg hv (hp.trans_le hd).le)]
  exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (div_nonneg hv (hp.trans_le hd).le)
    (div_le_div_of_nonneg_left hv hp hd) _) (abs_nonneg _)) hu

end Near
