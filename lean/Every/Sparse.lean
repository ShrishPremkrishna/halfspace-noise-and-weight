import Every.Row
import RegNoise.EndLoss

/-! The sharp Gaussian upper bound on the sparse singleton projection. -/
noncomputable section
namespace Regular.Noise.Every
open Real Finset MeasureTheory Set
variable {n : ℕ}

lemma factor_slope {x : ℝ} (hx : 0 ≤ x) :
    3 * sin x ≤ x * (2 + cos x) := by
  rcases le_total 3 x with h|h
  · linarith [sin_le_one x, mul_le_mul_of_nonneg_left (neg_one_le_cos x) hx]
  let F (t : ℝ) := t * (2 + cos t) - 3 * sin t
  have hd (t : ℝ) : HasDerivAt F (2*(1-cos t)-t*sin t) t := by
    have he := ((hasDerivAt_id' t).mul ((hasDerivAt_cos t).const_add 2)).sub
      ((hasDerivAt_sin t).const_mul 3)
    convert he using 1; ring
  have hm : MonotoneOn F (Icc 0 3) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [(hd t).deriv]
    obtain ⟨hl,hu⟩ := interior_subset ht
    have hp : 0 ≤ sin (t/2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_gt_three])
    have hg : 0 ≤ cos (t/2) := cos_nonneg_of_mem_Icc ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩
    have h1 : cos (t/2)*(t/2) ≤ sin (t/2) := by
      refine le_trans ?_ (tan_quartic (by linarith) (by linarith [pi_gt_three]))
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hg
    have c := cos_two_mul_eq_one_sub (t/2)
    have s := sin_two_mul (t/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at c s
    rw [c,s]
    linarith only [mul_le_mul_of_nonneg_left h1 hp]
  have he := hm ⟨le_rfl,by norm_num⟩ ⟨hx,h⟩ hx
  simp only [F,sin_zero,zero_mul,mul_zero] at he
  linarith

lemma sparse_factor {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/3) (x : ℝ) :
    exp (-p*x^2/2) ≤ 1-p*(1-cos x) := by
  let F (t : ℝ) := exp (p*t^2/2) * (1-p*(1-cos t))
  have hd (t : ℝ) : HasDerivAt F
      (exp (p*t^2/2)*p*(t*(1-p*(1-cos t))-sin t)) t := by
    have he := (((((hasDerivAt_id' t).pow 2).const_mul p).div_const 2).exp).mul
      ((((hasDerivAt_cos t).const_sub 1).const_mul p).const_sub 1)
    convert he using 1; simp only [Pi.pow_apply]; ring
  have hm : MonotoneOn F (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [(hd t).deriv]
    have h : 0 ≤ t := interior_subset ht
    apply mul_nonneg (by positivity)
    linarith only [factor_slope h, mul_le_mul_of_nonneg_left hp'
      (mul_nonneg h (sub_nonneg.mpr (cos_le_one t)))]
  have he := hm (show (0:ℝ) ∈ Set.Ici 0 from Set.mem_Ici.mpr le_rfl) (show |x| ∈ Set.Ici (0:ℝ) from abs_nonneg x) (abs_nonneg x)
  simp [F, sq_abs, cos_abs] at he
  rw [show -p*x^2/2 = -(p*x^2/2) by ring, exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  linarith

lemma sparse_majorant (a : Fin n → ℝ) (ha : dot a a = 1)
    {q : ℝ} (hq : 0 < q) (hq' : q^2 ≤ 1/3) (t : ℝ) :
    exp (-t^2/2) ≤ sparseCF a q t := by
  have e : (∏ i, exp (-(q^2)*(t*a i/q)^2/2)) = exp (-t^2/2) := by
    rw [← exp_sum]
    congr 1
    have he (i) : -(q^2)*(t*a i/q)^2/2 = -t^2/2 * a i ^ 2 := by field_simp
    simp only [he, ← mul_sum, ← dot_self_eq, ha, mul_one]
  rw [← e, sparseCF]
  exact prod_le_prod₀ (fun _ _ => (exp_pos _).le) fun i _ => sparse_factor (sq_nonneg q) hq' _

lemma sparse_upper (a : Fin n → ℝ) (ha : dot a a = 1)
    {q : ℝ} (hq : 0 < q) (hq' : q^2 ≤ 1/3) :
    sparseMean a q abs / q ≤ k0 := by
  obtain ⟨hi,he⟩ := sparse_moment a hq
  rw [he, k0_eq_int]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact setIntegral_mono_on hi one_sub_gauss_integrable measurableSet_Ioi
    (fun t _ => div_le_div_of_nonneg_right
      (sub_le_sub_left (sparse_majorant a ha hq hq' t) 1) (sq_nonneg t))

lemma singleton_bound (a u : Fin n → ℝ) {q : ℝ} (hq : 0 < q) (hq' : q^2 ≤ 1/3) :
    dot u (maskDir a q) ≤ k0 * √(dot u u) := by
  rcases (dot_self_nonneg u).eq_or_lt with h|h
  · rw [(dot_self_eq_zero u).mp h.symm]; simp
  let b := (√(dot u u))⁻¹ • u
  have he : dot b b = 1 := by
    unfold b
    rw [dot_smul_left,dot_smul_right,← mul_assoc,← sq,inv_pow,sq_sqrt h.le,inv_mul_cancel₀ h.ne']
  have hh := (maskDir_test a b hq (by linarith)).trans (sparse_upper b he hq hq')
  unfold b at hh
  rw [dot_smul_left, inv_mul_le_iff₀ (sqrt_pos.mpr h)] at hh
  exact hh.trans_eq (mul_comm _ _)

#print axioms singleton_bound
end Regular.Noise.Every
