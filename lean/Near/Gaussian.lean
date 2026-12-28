import Near.Tests
import Near.Variation

/-! Gaussian averages used to evaluate both terms of the derivative. -/
noncomputable section
namespace Near
open Real Regular Regular.Noise MeasureTheory Filter Topology Set
variable {t r : ℝ}

abbrev sl := Regular.Noise.slope
def J (t x : ℝ) := -jet t 2 x / t^2

lemma sl_square (ht : t^2 < 1) : 1 + sl t^2 = 1/(1-t^2) := by
  have hp := sub_pos.mpr ht
  rw [sl, Regular.Noise.slope,div_pow,sq_sqrt hp.le]
  field_simp; ring

lemma sl_deriv (ht : t^2 < 1) : HasDerivAt sl (1 / √(1-t^2)^3) t := by
  have hp := sub_pos.mpr ht
  have hd := sqrt_pos.mpr hp
  have h := (((hasDerivAt_id' t).pow 2).const_sub 1).sqrt hp.ne'
  refine ((hasDerivAt_id' t).div h hd.ne').congr_deriv ?_
  simp only [Pi.pow_apply,Nat.cast_ofNat]
  field_simp
  rw [sq_sqrt hp.le]; norm_num; ring

lemma H_first (t x : ℝ) : jet t 1 x = 2 * sl t * phi (sl t * x) := by
  rw [jet,H_iter t 0 0,gd_zero,pow_one,sub_zero,sl,Regular.Noise.slope,div_mul_eq_mul_div]

lemma H_eq (t x : ℝ) : H t 0 x = Q1 (sl t * x) := by
  rw [Regular.Noise.H,sub_zero,sl,Regular.Noise.slope,div_mul_eq_mul_div]

lemma J_eq {t : ℝ} (ht : t ≠ 0) (x : ℝ) :
    J t x = (2 * phi (sl t * x) * x) * (1 / √(1-t^2)^3) * t := by
  rw [J,jet_second,H_first]
  simp only [sl,Regular.Noise.slope,div_pow]
  field_simp

lemma J_spatial (ht : t^2 < 1) (x : ℝ) :
    x * jet t 1 x - jet t 2 x = J t x := by
  have hd := sqrt_pos.mpr (sub_pos.mpr ht)
  rw [J,jet_second,H_first]
  by_cases h : t = 0
  · simp [h,sl,Regular.Noise.slope]
  simp only [sl,Regular.Noise.slope]
  field_simp
  rw [sq_sqrt (sub_pos.mpr ht).le]; ring

lemma H_time (ht : t ∈ window) (x : ℝ) :
    HasDerivAt (fun v => H v 0 x) (J t x / t) t := by
  have hp := window_pos ht
  have hd := sl_deriv (show t^2 < 1 by linarith [(window_sq ht).2])
  simp only [H_eq]
  refine ((Q1_deriv_phi _).comp t (hd.mul_const x)).congr_deriv ?_
  rw [J_eq hp.ne',mul_div_cancel_right₀ _ hp.ne']
  ring

lemma gauss_signed (hr : r^2 < 1) :
    Eg (fun x => Real.sign x * jet r 2 x) = -(r^3 * DG r) := by
  have he (x : ℝ) : Real.sign x * jet r 2 x =
      -(sl r ^ 3) * (2 * phi (sl r * x) * |x|) := by
    rw [jet_second,H_first,← sign_mul_abs' x]; ring
  have hp := sub_pos.mpr hr
  have hd := sqrt_pos.mpr hp
  simp only [he,Eg,mul_assoc (-(sl r ^ 3)),integral_const_mul]
  change -(sl r ^ 3) * Eg (fun x => 2 * phi (sl r * x) * |x|) = _
  rw [phi_abs_scaled,sl_square hr,sl,Regular.Noise.slope,DG]
  field_simp
  rw [sq_sqrt hp.le]

lemma Q_sq_d (u : ℝ) : HasDerivAt (fun v => Eg fun x => Q1 (v*x)^2)
    (Eg (fun x => 2 * Q1 (u*x) * (2 * phi (u*x) * x))) u := by
  refine Eg_deriv (F := fun v x => Q1 (v*x)^2)
    (D := fun v x => 2 * Q1 (v*x) * (2 * phi (v*x) * x))
    (B := fun x => 4 * |x|) (fun _ => by fun_prop) (fun _ => by fun_prop) ?_ ?_ ?_ ?_ u
  · intro a x
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (Q1_bound _)
  · simp only [GInt,mul_assoc]
    exact phi_abs_int.const_mul _
  · intro a x
    simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    calc
      _ ≤ 2 * 1 * (2 * 1 * |x|) := by gcongr; exact Q1_bound _; exact phi_bound _
      _ = _ := by ring
  · intro a x
    refine (((Q1_deriv_phi _).comp a ((hasDerivAt_id' a).mul_const x)).pow 2).congr_deriv ?_
    simp

lemma gauss_product (ht : t ∈ window) :
    Eg (prodJet t 2) = -(t^4 * DG (t^2)) := by
  obtain ⟨hl,hh⟩ := window_sq ht
  have hp := window_pos ht
  have ht' : t < 1 := by linarith [ht.2]
  have he := (Q_sq_d (sl t)).comp t (sl_deriv (show t^2 < 1 by linarith))
  have hd : HasDerivAt (fun v => G (v^2))
      (Eg (fun x => 2 * Q1 (sl t*x) * (2 * phi (sl t*x) * x)) * (1 / √(1-t^2)^3)) t := by
    apply he.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hp ht'] with v hv
    simp only [Function.comp_apply,← gauss_norm v hv.1.le hv.2,normCurve,H_eq]
  have hG := (G_deriv hl hh).comp t (hasDerivAt_pow 2 t)
  have hu := hd.unique hG
  push_cast at hu
  have heq (x : ℝ) : prodJet t 2 x = (-(t^3)/2 * (1 / √(1-t^2)^3)) *
      (2 * Q1 (sl t*x) * (2 * phi (sl t*x) * x)) := by
    have h := J_eq hp.ne' x
    rw [J,div_eq_iff (by positivity : t^2 ≠ 0)] at h
    rw [prodJet,jet,iteratedDeriv_zero,H_eq]
    linear_combination - Q1 (sl t*x) * h
  unfold Eg
  simp only [heq,mul_assoc (-(t^3)/2 * (1 / √(1-t^2)^3)), integral_const_mul]
  unfold Eg at hu
  linear_combination -(t^3)/2 * hu

end Near
