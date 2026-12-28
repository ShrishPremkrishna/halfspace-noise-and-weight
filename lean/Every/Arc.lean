import RegNoise.GaussSpec

noncomputable section
namespace Regular.Noise.Every
open Real Set

lemma arc_cubic {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1/2) :
    q + q^3/6 ≤ arcsin q := by
  let F (x : ℝ) := arcsin x - (x+x^3/6)
  have hd (x : ℝ) (h : x ∈ Icc (0:ℝ) (1/2)) :
      HasDerivAt F (1/√(1-x^2)-(1+x^2/2)) x := by
    obtain ⟨l,u⟩ := h
    have h' := (hasDerivAt_arcsin (x := x) (by linarith) (by linarith)).sub
      ((hasDerivAt_id' x).add (((hasDerivAt_id' x).pow 3).div_const 6))
    convert h' using 1
    norm_num; ring
  have hm : MonotoneOn F (Icc 0 (1/2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x h => (hd x h).continuousAt.continuousWithinAt)
      (fun x h => (hd x (interior_subset h)).differentiableAt.differentiableWithinAt)
      fun x h => ?_
    have hs := interior_subset h
    rw [(hd x hs).deriv]
    obtain ⟨l,u⟩ := hs
    have hp : 0 < 1-x^2 := by nlinarith
    rw [sub_nonneg, le_div_iff₀ (sqrt_pos.mpr hp)]
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow, sq_sqrt hp.le]
    linarith only [show 0 ≤ x^6 by positivity, show 0 ≤ x^4 by positivity]
  have h := hm ⟨le_rfl, by norm_num⟩ ⟨hq,hq'⟩ hq
  simp only [F, arcsin_zero] at h
  linarith

lemma arc_high {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1/2) :
    G (1-2*q^2) ≤ 1-2*q*(0.6366*(1+q^2/6)) := by
  have h : arcsin (1-2*q^2) = π/2-2*arcsin q := by
    have h1 := arcsin_le_pi_div_two q
    have h0 : 0 ≤ arcsin q := by simpa using monotone_arcsin hq.le
    rw [← arcsin_sin (x := π/2-2*arcsin q) (by linarith) (by linarith),
      sin_pi_div_two_sub, cos_two_mul_eq_one_sub, sin_arcsin (by linarith) (by linarith)]
  have hk : (0.6366:ℝ) ≤ 2 / π := by
    rw [le_div_iff₀ pi_pos]; linarith [pi_lt_d4]
  have ht := mul_le_mul hk (arc_cubic hq.le hq') (by positivity) (by positivity)
  rw [G,h]
  linarith only [ht, show 2/π*(π/2) = 1 by field_simp]

end Regular.Noise.Every
