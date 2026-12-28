import Near.CompactJet

/-! Correlating the skewness term with a signed smooth test. -/
noncomputable section
namespace Near
open Real Finset Regular Regular.Noise
variable {n : ℕ} {a : Fin n → ℝ}

abbrev sgn (a : Fin n → ℝ) (x : Cube n) := Real.sign (lin a x)

lemma Z_small (ha : ∑ i, a i^2 = 1) (x : Cube n) :
    |Z a x| ≤ √(mass4 a) := by
  unfold Regular.Noise.Z lin
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul,abs_pow,abs_sg,mul_one]
  exact sum_abs_cube a ha

lemma Z_Lip {q : ℝ → ℝ} {L : ℝ} (hq : Lip q L) (a : Fin n → ℝ) :
    |Ex (fun x => q (lin a x) * Z a x)| ≤ L * mass4 a := by
  have h (i : Fin n) : |Ex (fun x => q (lin a x) * sg (x i))| ≤ L * |a i| := by
    rw [← flip_mean i (fun x => q (lin a x))]
    refine Ex_abs_bound fun x => ?_
    rw [abs_div,abs_mul,abs_sg,one_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have he := hq (lin a x) (lin a (fl i x))
    rw [lin_fl,sub_sub_cancel,abs_mul,abs_mul,abs_sg,mul_one,
      abs_of_pos (by norm_num : (0:ℝ)<2)] at he
    rw [lin_fl]; linarith
  rw [Regular.Noise.Z,Ex_mul_lin,dot,mass4,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul,abs_pow]
  refine (mul_le_mul_of_nonneg_left (h i) (by positivity)).trans_eq ?_
  rw [mul_left_comm,← pow_succ,show (3:ℕ)+1 = 4 by decide,
      Even.pow_abs (by decide : Even 4)]

lemma Z_sgn (ha : ∑ i, a i^2 = 1) :
    |Ex (fun x => sgn a x * Z a x)| ≤ 268 * mass4 a := by
  let u := fun i => a i ^ 3
  have h₀ : dot u u ≤ mass4 a := by
    rw [dot_self_eq,mass4]
    refine sum_le_sum fun i _ => ?_
    have hs := sq_le_dot a i
    rw [dot_self_eq,ha] at hs
    unfold u
    linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ a i ^ 4 by positivity)]
  have h₁ : dot u a = mass4 a := sum_congr rfl fun i _ => by unfold u; ring
  have h₂ := (dot_cs u (chow a - k0 • a)).trans
    (mul_le_mul h₀ (chow_dist_sq a ha) (dot_self_nonneg _) (mass4_nonneg a))
  rw [dot_sub_right,dot_smul_right,h₁] at h₂
  have h₃ : |dot u (chow a) - k0 * mass4 a| ≤ 267 * mass4 a := by
    have hm := mass4_nonneg a
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    linarith only [h₂,sq_nonneg (mass4 a)]
  rw [Regular.Noise.Z,Ex_mul_lin]
  change |dot u (chow a)| ≤ _
  obtain ⟨h,h'⟩ := abs_le.mp h₃
  exact abs_le.mpr ⟨by linarith [mul_nonneg k0_pos.le (mass4_nonneg a),mass4_nonneg a],
    by linarith [mul_le_of_le_one_left (mass4_nonneg a) k0_le_one]⟩

lemma Z_test {q q' : ℝ → ℝ} {L : ℝ}
    (hd : ∀ x, HasDerivAt q (q' x) x) (hl : ∀ x, |q' x| ≤ L)
    (ha : ∑ i, a i^2 = 1) :
    |Ex (fun x => sgn a x * Z a x * q (lin a x))| ≤ (L + |q 0| * 268) * mass4 a := by
  have h : Lip (fun y => Real.sign y * (q y - q 0)) L := by
    have h₀ (x) := (hd x).sub_const (q 0)
    apply Lip.off_zero (signed_cont (continuous_iff_continuousAt.mpr fun x => (h₀ x).continuousAt)
      (sub_self _) fun x => (h₀ x).differentiableAt)
    intro x hx
    have h' := signed_deriv_ne hx (h₀ x)
    rw [h'.deriv]
    exact ⟨h'.differentiableAt,(sign_prod_le _ _).trans (hl x)⟩
  have he (x : Cube n) : sgn a x * Z a x * q (lin a x) =
      Real.sign (lin a x) * (q (lin a x) - q 0) * Z a x + q 0 * (sgn a x * Z a x) := by
    unfold sgn; ring
  rw [Ex_congr he,Ex_add,Ex_mul_left,add_mul,mul_assoc]
  refine (abs_add_le _ _).trans (add_le_add (Z_Lip h a) ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (Z_sgn ha) (abs_nonneg _)

end Near
