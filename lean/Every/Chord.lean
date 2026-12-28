import Every.Arc
import Third.Proof

/-! A chord in the squared correlation for the lower half. -/
noncomputable section
namespace Regular.Noise.Every
open Real Set

lemma slope_diff {x : ℝ} (hl : 0 ≤ x) (hu : x ≤ 1/2) :
    1/√(1-x^2)-1 = x^2/(√(1-x^2)*(1+√(1-x^2))) := by
  have hp : 0 < 1-x^2 := by nlinarith
  have hs := sq_sqrt hp.le
  have h := sqrt_pos.mpr hp
  field_simp
  linarith

lemma slope_chord {x c : ℝ} (hl : 0 ≤ x) (hu : x ≤ 1/2) (hc : 0 ≤ c) (hc' : c ≤ 1) :
    0 ≤ c+c^3*(1/√(1-x^2)-1)-(1/√(1-(c*x)^2))*c := by
  have hx : 0 ≤ c*x := by positivity
  have ht : c*x ≤ x := mul_le_of_le_one_left hl hc'
  have h : 1/√(1-(c*x)^2)-1 ≤ c^2*(1/√(1-x^2)-1) := by
    rw [slope_diff hx (ht.trans hu), slope_diff hl hu, mul_pow, ← mul_div_assoc]
    have hp : 0 < 1-x^2 := by nlinarith
    have he : √(1-x^2) ≤ √(1-(c*x)^2) := sqrt_le_sqrt
      (sub_le_sub_left (pow_le_pow_left₀ hx ht 2) 1)
    rw [mul_pow] at he
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul he (add_le_add_right he _) (by positivity) (by positivity))
  linarith only [mul_le_mul_of_nonneg_left h hc]

lemma arc_scale {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) :
    arcsin (c*(1/2)) ≤ c*(1/2)+c^3*(arcsin (1/2)-1/2) := by
  let F (x : ℝ) := c*x+c^3*(arcsin x-x)-arcsin (c*x)
  have hd (x : ℝ) (h : x ∈ Icc (0:ℝ) (1/2)) :
      HasDerivAt F (c+c^3*(1/√(1-x^2)-1)-(1/√(1-(c*x)^2))*c) x := by
    obtain ⟨l,u⟩ := h
    have ht : c*x ≤ x := mul_le_of_le_one_left l hc'
    have hx : 0 ≤ c*x := by positivity
    have he := (hasDerivAt_id' x).const_mul c
    have H := (he.add (((hasDerivAt_arcsin (x := x) (by linarith) (by linarith)).sub
      (hasDerivAt_id' x)).const_mul (c^3))).sub
      ((hasDerivAt_arcsin (x := c*x) (by linarith) (by linarith)).comp x he)
    simpa only [mul_one] using! H
  have hm : MonotoneOn F (Icc 0 (1/2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x h => (hd x h).continuousAt.continuousWithinAt)
      (fun x h => (hd x (interior_subset h)).differentiableAt.differentiableWithinAt)
      fun x h => ?_
    have hs := interior_subset h
    rw [(hd x hs).deriv]
    exact slope_chord hs.1 hs.2 hc hc'
  have he := hm ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
  simpa [F,sub_nonneg] using he

theorem arc_chord {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1/2) :
    G r ≤ r*((1-4*r^2)*(2/π)+4*r^2*(2/3)) := by
  have h := arc_scale (c := 2*r) (by positivity) (by linarith)
  rw [show 2*r*(1/2) = r by ring] at h
  rw [G]
  linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2/π),
    congrArg (fun x => r^3*x) Third.gaussian]

end Regular.Noise.Every
