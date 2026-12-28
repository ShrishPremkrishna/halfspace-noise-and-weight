import Every.BiasPanels
import Every.Arc
import Third.Proof

noncomputable section
namespace Regular.Noise.Every
open Real Set

def upper (q : ℝ) := 1/3+0.736*(q-0.5)+0.16*(q-0.5)^2

lemma const_pi : (2:ℝ) / π ≤ 0.63663 := by
  rw [div_le_iff₀ pi_pos]; linarith [pi_gt_d6]

lemma arc_end {q : ℝ} (hl : 0.41 ≤ q) (hu : q ≤ 0.5) :
    G (1-2*q^2) ≤ 1-2*upper q := by
  let F (t : ℝ) := upper t - G t
  have hd (x : ℝ) (hx : x ∈ Icc (0.41:ℝ) 0.5) :
      HasDerivAt F (0.736+0.32*(x-0.5)-(2/π)*(1/√(1-x^2))) x := by
    obtain ⟨h,k⟩ := hx
    have a := (hasDerivAt_id' x).sub_const (0.5:ℝ)
    have e := ((((a.const_mul 0.736).const_add (1/3:ℝ)).add
      ((a.pow 2).const_mul 0.16))).sub
      ((hasDerivAt_arcsin (x := x) (by linarith) (by linarith)).const_mul (2/π))
    convert e using 1
    · funext y; simp only [F, upper, G, Pi.sub_apply, Pi.add_apply, Pi.pow_apply]
    · norm_num; ring
  have hm : MonotoneOn F (Icc 0.41 0.5) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x h => (hd x h).continuousAt.continuousWithinAt)
      (fun x h => (hd x (interior_subset h)).differentiableAt.differentiableWithinAt)
      fun x h => ?_
    have hs := interior_subset h
    rw [(hd x hs).deriv]
    obtain ⟨l,u⟩ := hs
    have hp : 0 < 1-x^2 := by nlinarith
    rw [sub_nonneg, ← mul_div_assoc, mul_one, div_le_iff₀ (sqrt_pos.mpr hp)]
    refine const_pi.trans (le_of_sq_le_sq ?_ (mul_nonneg (by linarith) (sqrt_nonneg _)))
    rw [mul_pow, sq_sqrt hp.le]
    exact (slope_panel l u).le
  have h := hm ⟨hl,hu⟩ ⟨by norm_num,le_rfl⟩ hu
  have he : G 0.5 = 1/3 := by norm_num [G, show (0.5:ℝ) = 1/2 by norm_num, Third.gaussian]
  change upper q - G q ≤ upper 0.5 - G 0.5 at h
  rw [he, show upper 0.5 = 1/3 by norm_num [upper]] at h
  have ha : arcsin (1-2*q^2) = π/2-2*arcsin q := by
    have hp := arcsin_le_pi_div_two q
    have h0 : 0 ≤ arcsin q := by simpa using monotone_arcsin (by linarith : 0 ≤ q)
    rw [← arcsin_sin (x := π/2-2*arcsin q) (by linarith) (by linarith),
      sin_pi_div_two_sub, cos_two_mul_eq_one_sub, sin_arcsin (by linarith) (by linarith)]
  rw [G,ha]
  unfold G at h
  linarith only [h,show 2/π*(π/2) = 1 by field_simp]

lemma tangents {y d v b q Q : ℝ}
    (hv : 0 ≤ v) (hvd : v ≤ d) (hd : d ≤ 1/2) (hq : 0 ≤ q) (hqQ : q ≤ Q)
    (hb : 0 ≤ b) (hb' : b < 1)
    (hQ : 2*0.5774*(1-b)*(Q-b*0.5643) ≤ 2/3*((1-b)^2-4*Q^4))
    (hy : y^2 ≤ 2/3*((1-b)^2*v + 4*q^4*(d-v))) :
    y + b*(√(2/π)*√v) - q*v ≤ b*0.5643+(1-b)*0.5774-q/2 := by
  have hs : √(2/π)*√v ≤ 0.5643*(v+1/2) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, sq_sqrt hv, sq_sqrt (by positivity : (0:ℝ) ≤ 2/π)]
    linarith only [mul_le_mul_of_nonneg_right const_pi hv, hv, sq_nonneg (v-1/2)]
  have hp : 0 < 0.5774*(1-b) := mul_pos (by norm_num) (by linarith)
  have hy' : y ≤ (1-b)*0.5774 + (Q-b*0.5643)*(v-1/2) := by
    apply le_of_mul_le_mul_left _ hp
    have he := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq hqQ 4) (sub_nonneg.mpr hvd)
    have hu := mul_le_mul_of_nonneg_left hd (show 0 ≤ Q^4 by positivity)
    have hx := mul_le_mul_of_nonneg_right hQ (show 0 ≤ 1/2-v by linarith)
    linarith only [hy,he,hu,hx,sq_nonneg (1-b),sq_nonneg (y-0.5774*(1-b))]
  linarith only [hy',mul_le_mul_of_nonneg_left hs hb,
    mul_nonneg (sub_nonneg.mpr hqQ) (show 0 ≤ 1/2-v by linarith)]

lemma unrestricted {y d v q : ℝ}
    (hd : d ≤ 1/2)
    (hy : y^2 ≤ 2/3*(v + 4*q^4*(d-v))) :
    6*q*(1-4*q^4)*(y-q*v) ≤ (1-4*q^4)^2+3*q^2*(4*q^4) := by
  have hh := mul_le_mul_of_nonneg_left hd (show 0 ≤ q^6 by positivity)
  linarith only [mul_le_mul_of_nonneg_left hy (sq_nonneg q), hh,
    sq_nonneg (3*q*y-(1-4*q^4))]

end Regular.Noise.Every
