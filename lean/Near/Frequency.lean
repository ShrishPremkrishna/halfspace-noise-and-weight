import RegNoise.AssembleHomogeneous

/-! A logarithmic derivative estimate for an inhomogeneous evolution. -/
noncomputable section
namespace Near
open Real Set Regular Regular.Noise

def window := Icc (2/3:ℝ) (3/4)

lemma window_pos {x : ℝ} (h : x ∈ window) : 0 < x := by linarith [h.1]
lemma window_sq {x : ℝ} (h : x ∈ window) : 2/5 ≤ x^2 ∧ x^2 ≤ 3/5 := by
  constructor <;> nlinarith [h.1,h.2]

lemma increment {f g : ℝ → ℝ} {x y : ℝ} (hxy : x < y)
    (hd : ∀ t ∈ Icc x y, HasDerivAt f (g t) t) :
    ∃ t ∈ Ioo x y, g t * (y - x) = f y - f x := by
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope f g hxy
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu => hd u (Ioo_subset_Icc_self hu))
  exact ⟨t,ht,(eq_div_iff (sub_pos.mpr hxy).ne').mp he⟩

lemma log_upper : log (10:ℝ) ≤ 3 := by
  rw [log_le_iff_le_exp (by norm_num)]
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5/2)
    (show 5/2 ≤ exp 1 by linarith [exp_one_gt_d9]) 3
  rw [← exp_natCast_mul] at h
  norm_num at h
  linarith

theorem frequency_bound (E A E' A' : ℝ → ℝ)
    (hE : ∀ t ∈ window, HasDerivAt E (E' t) t)
    (hA : ∀ t ∈ window, HasDerivAt A (A' t) t)
    (hlo : ∀ t ∈ window, 1/10^172 ≤ E t)
    (hhi : ∀ t ∈ window, E t ≤ 10^5)
    (he : ∀ t ∈ window, 2*A t - 2*E t ≤ t*E' t)
    (ha : ∀ t ∈ window, - E t ≤ t*(A' t - A t/E t*E' t))
    {x : ℝ} (hx : x ∈ window) (hx' : x ≤ 18/25) :
    A x ≤ 10000 * E x := by
  have hp (u) (hu : u ∈ window) : 0 < E u := lt_of_lt_of_le (by positivity) (hlo u hu)
  let q (u : ℝ) := A u / E u
  let q' (u : ℝ) := (A' u - q u * E' u) / E u
  have hd (u) (hu : u ∈ window) : HasDerivAt q (q' u) u := by
    refine ((hA u hu).div (hE u hu) (hp u hu).ne').congr_deriv ?_
    unfold q' q
    have := hp u hu; field_simp
  have hl (u) (hu : u ∈ window) : -2 ≤ q' u := by
    have h := (le_div_iff₀ (hp u hu)).mpr (show -1 * E u ≤
        u * (A' u - q u * E' u) by rw [neg_one_mul]; exact ha u hu)
    rw [mul_div_assoc] at h
    change -1 ≤ u * q' u at h
    by_contra! h'
    linarith [mul_lt_mul_of_pos_left h' (window_pos hu),hu.1]
  by_contra! H
  have hxq : 10000 < q x := (lt_div_iff₀ (hp x hx)).mpr H
  have hxv : x < 3/4 := by linarith
  have hm : Icc x (3/4) ⊆ window := Icc_subset_Icc hx.1 le_rfl
  obtain ⟨u,hu,hlog⟩ := increment (f := fun z => log (E z)) (g := fun z => E' z / E z)
    hxv (fun z hz => (hE z (hm hz)).log (hp z (hm hz)).ne')
  have hw := hm (Ioo_subset_Icc_self hu)
  obtain ⟨v,hv,heq⟩ := increment (g := q') hu.1
    (fun z hz => hd z (hm (Icc_subset_Icc_right hu.2.le hz)))
  have hvw := hm (Icc_subset_Icc_right hu.2.le (Ioo_subset_Icc_self hv))
  have huq : 9999 < q u := by
    linarith only [mul_le_mul_of_nonneg_right (hl v hvw) (sub_nonneg.mpr hu.1.le),
      heq,hxq,hx.1,hu.2]
  have hua : 9999 * E u < A u := (lt_div_iff₀ (hp u hw)).mp huq
  have hdu : 19000 ≤ E' u / E u := by
    rw [le_div_iff₀ (hp u hw)]
    by_contra! hn
    have h₁ := mul_lt_mul_of_pos_left hn (window_pos hw)
    linarith only [h₁, he u hw,hua,mul_le_mul_of_nonneg_right hw.2 (hp u hw).le,hp u hw]
  have top : 3/4 ∈ window := ⟨by norm_num, le_rfl⟩
  have hb := log_le_log (hp _ top) (hhi _ top)
  have hc := log_le_log (by positivity : (0:ℝ) < 1/10^172) (hlo x hx)
  rw [log_pow] at hb
  rw [one_div,log_inv,log_pow] at hc
  norm_num at hb hc
  linarith only [hb,hc,hlog,hx',log_upper,
    mul_le_mul_of_nonneg_right hdu (sub_nonneg.mpr hxv.le)]

end Near
