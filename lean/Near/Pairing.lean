import Near.Force

/-! The mean square of the error and its correlation with the time derivative. -/
noncomputable section
namespace Near
open Real Finset Regular Regular.Noise
variable {n : ℕ} {a : Fin n → ℝ} {t : ℝ}

def gapCurve (a : Fin n → ℝ) (t : ℝ) := stab (t^2) (sgn a) - G (t^2)

lemma mixed_est (ht : t ∈ window) (ha : ∑ i, a i^2 = 1) {j : ℕ} (hj : j = 0 ∨ j = 2) :
    |Ex (fun x => T t (sgn a) x * jet t j (lin a x)) -
      Eg (fun x => Real.sign x * jet (t^2) j x) / t^j| ≤ 400000 * mass4 a := by
  have he := transfer ht ha j (by omega)
  rw [T_adj] at he
  have hm := mass4_nonneg a
  have hh := signed_value (sq_nonneg t) ((window_sq ht).2.trans (by norm_num : (3:ℝ)/5 ≤ 3/4))
    hj ha
  refine (abs_sub_le _ _ _).trans (add_le_add he (d := 40000 * mass4 a) ?_ |>.trans_eq ?_)
  · rw [← sub_div,abs_div,abs_of_pos (pow_pos (window_pos ht) _),
      div_le_iff₀ (pow_pos (window_pos ht) _)]
    have hl : (2:ℝ)/5 ≤ t^j := by
      rcases hj with rfl | rfl
      · norm_num
      · exact (window_sq ht).1
    exact hh.trans (by linarith only [hm,mul_le_mul_of_nonneg_left hl hm])
  · ring

lemma mixed_value (ht : t ∈ window) (ha : ∑ i, a i^2 = 1) :
    |Ex (fun x => T t (sgn a) x * smooth a t x) - G (t^2)| ≤ 400000 * mass4 a := by
  have he := mixed_est ht ha (j := 0) (Or.inl rfl)
  have hg := sign_arcsin (t^2) (sq_nonneg _) (by linarith [(window_sq ht).2])
  simp only [signCurve,sub_zero] at hg
  simpa only [jet,iteratedDeriv_zero,smooth,pow_zero,div_one,hg] using he

lemma smooth_value (ht : t ∈ window) (ha : ∑ i, a i^2 = 1) :
    |Ex (fun x => smooth a t x ^ 2) - G (t^2)| ≤ 1280000 * mass4 a := by
  have he := compare_test (prod_test (window_pos ht).le ht.2 (j := 0) (Or.inl rfl)) ha
  have hg := gauss_norm t (window_pos ht).le (by linarith [ht.2])
  rw [show prodJet t 0 = (fun x => H t 0 x ^ 2) by funext x; simp [prodJet,jet,sq]] at he
  simpa only [smooth,← hg,normCurve,
    show (100:ℝ) * 12800 = 1280000 by norm_num] using he

theorem size_bound (ht : t ∈ window) (ha : ∑ i, a i^2 = 1) :
    size (mass4 a) (err a t) ≤ gapCurve a t + 2100000 * mass4 a := by
  have he (x : Cube n) : err a t x ^ 2 =
      T t (sgn a) x ^ 2 - 2 * (T t (sgn a) x * smooth a t x) + smooth a t x ^ 2 := by
    rw [err]; ring
  rw [size,Ex_congr he,Ex_add,Ex_sub,Ex_mul_left,← stab_sq,gapCurve]
  linarith only [abs_le.mp (mixed_value ht ha),abs_le.mp (smooth_value ht ha),mass4_nonneg a]

lemma divide_est {X g C : ℝ} (ht : t ∈ window) (hc : 0 ≤ C)
    (he : |X - -(t^4 * g)| ≤ C) : |-X / t^2 - t^2 * g| ≤ 5/2 * C := by
  have hp := window_pos ht
  rw [show -X / t^2 - t^2 * g = -(X - -(t^4 * g))/t^2 by field_simp; ring,abs_div,
    abs_neg,abs_of_pos (by positivity : 0 < t^2),div_le_iff₀ (by positivity)]
  exact he.trans (by linarith only [mul_le_mul_of_nonneg_left (window_sq ht).1 hc])

lemma mixed_J (ht : t ∈ window) (ha : ∑ i, a i^2 = 1) :
    |Ex (fun x => T t (sgn a) x * J t (lin a x)) - t^2 * DG (t^2)| ≤ 1000000 * mass4 a := by
  have he := mixed_est ht ha (j := 2) (Or.inr rfl)
  have hp := window_pos ht
  have hm := mass4_nonneg a
  rw [gauss_signed (show (t^2)^2 < 1 by nlinarith [(window_sq ht).2,sq_nonneg t]),
    show -((t^2)^3 * DG (t^2)) / t^2 = -(t^4 * DG (t^2)) by field_simp] at he
  simp only [J,← mul_div_assoc,mul_neg,Ex_div,Ex_neg]
  exact (divide_est ht (by positivity) he).trans_eq (by ring)

lemma smooth_J (ht : t ∈ window) (ha : ∑ i, a i^2 = 1) :
    |Ex (fun x => smooth a t x * J t (lin a x)) - t^2 * DG (t^2)| ≤ 3200000 * mass4 a := by
  have he := compare_test (prod_test (window_pos ht).le ht.2 (j := 2) (Or.inr rfl)) ha
  rw [gauss_product ht] at he
  have hm := mass4_nonneg a
  simp only [J,← mul_div_assoc,mul_neg,Ex_div,Ex_neg]
  exact (divide_est ht (by positivity) he).trans_eq (by ring)

end Near
