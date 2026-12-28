import Gap.Blocks
import Half.FullBlocks
import Half.Szarek
/-! # The base theorems on `Stable`, with the rate

The proofs are the old ones with `2/π + rate (mass k)` in place of 2/π. The
certificates only use 3.14159265358979 for π, and `target_upper` drops t⁴/4,
which is far more than the rate asks for. -/
open Halfspace Halfspace.Two Halfspace.Two.Test
open private lower upper from Half.TestLightGuard
open private circle_cost remove_dir remove_bound from Half.ListSwitch
open private absent from Half.ListScale
open private pair_length_cmp pair_circle_cmp from Half.ListPairCheck
namespace Gap.Halfspace.Two.Test
open Finset
variable {n : ℕ} {w : Fin n → ℕ} {g : Groups} {p : Plan} {f : Cubic} {a : Prices}
/-- A coordinate reflection also reflects the perturbation, which
need not be small enough to preserve signs. -/
lemma reflect_stable {k : Fin n → ℤ} {r : ℝ}
    (hs : Stable (block fun i => (k i).natAbs) r) : Stable k r := by
  intro v ho hv hf
  let b := block fun i => (k i).natAbs
  let y := fun i => if k i < 0 then -v i else v i
  have hb (i : Fin n) : vec b i = if k i < 0 then -vec k i else vec k i := by
    by_cases h : k i < 0
    · simp [b, vec, block, h, abs_of_neg h]
    · simp [b, vec, block, h, abs_of_nonneg (le_of_not_gt h)]
  have ho' : dot (vec b) y = 0 := by
    rw [← ho]
    exact sum_congr rfl fun i _ => by rw [hb]; unfold y; split <;> simp
  have hv' : dot y y ≤ r^2 := by
    rw [dot_self_eq] at hv ⊢
    simpa [y, ite_pow] using hv
  have he (i : Fin n) : (vec b + y) i =
      if k i < 0 then -(vec k + v) i else (vec k + v) i := by
    simp only [Pi.add_apply, hb, y]
    split <;> ring
  have hf' : Strict (vec b + y) := by
    intro x
    let z := fun i => if k i < 0 then !(x i) else x i
    have hz : lin (vec b + y) x = lin (vec k + v) z := by
      apply sum_congr rfl
      intro i _
      rw [he]
      unfold z
      split <;> simp only [sg_not, mul_neg, neg_mul]
    rw [hz]
    exact hf z
  have h := hs y ho' hv' hf'
  have he' : (fun i => |(vec b + y) i|) = (fun i => |(vec k + v) i|) := by
    funext i
    rw [he]; split <;> simp only [abs_neg]
  rw [← (X.reflect (vec k + v)).1, ← he', (X.reflect _).1]
  have hm : mass b = mass k := by
    unfold mass
    simp only [dot_self_eq]
    exact sum_congr rfl fun i _ => by rw [hb]; split <;> ring
  change 2/Real.pi+rate (mass b) < _ at h
  rwa [hm] at h
end Gap.Halfspace.Two.Test

namespace Gap.Halfspace.Two.Test
open Real Finset
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {v : Fin n → ℝ} {r t Y : ℝ}
/-- The zero perturbation can only occur for a strict block. -/
lemma at_center (hd : 0 < mass k)
    (hs : √(mass k * (2/π+rate (mass k))) < F (vec k)) : 2/π+rate (mass k) < W (vec k) := by
  have h := G.test_le (vec k) (vec k)
  simp only [sign_mul_self'] at h
  by_contra! hw
  exact hs.not_ge (h.trans (sqrt_le_sqrt (mul_le_mul_of_nonneg_left hw hd.le)))
/-- A uniform lower bound on the signed support suffices. The separate
center condition allows the same reduction for tie-free blocks. -/
theorem radial (hd : 0 < mass k) (hr : 0 ≤ r) (ht : r ≤ t)
    (hc : Strict (vec k) → Y ≤ 0)
    (hs : √((mass k + t^2) * (2/π+rate (mass k))) < F (vec k) + t * Y)
    (hy : ∀ v, dot (vec k) v = 0 → dot v v = 1 →
      Y ≤ drift k v + ties k (fun x => |lin v x|)) : Stable k r := by
  intro w ho hw hf
  have ht0 := hr.trans ht
  by_cases h : w = 0
  · rw [h, add_zero] at hf ⊢
    apply at_center hd
    have hh : √(mass k * (2/π+rate (mass k))) ≤ √((mass k + t^2) * (2/π+rate (mass k))) :=
      sqrt_le_sqrt (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg t))
        (add_nonneg (by positivity) (rate_pos _).le))
    exact (hh.trans_lt hs).trans_le (add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos ht0 (hc hf)))
  have hδ := hat_pos h
  have hδr := (sqrt_le_iff).mpr ⟨hr, hw⟩
  have he : √(dot w w) • hat w = w := by
    rw [hat, smul_smul, mul_inv_cancel₀ hδ.ne', one_smul]
  have horth : dot (vec k) (hat w) = 0 := by rw [hat, dot_smul_right, ho, mul_zero]
  have htest := switch_test hδ hδr ht (by rwa [he]) (safe_self r (vec k) (hat w))
    horth (hat_self h)
  rw [he, support_self] at htest
  by_contra! hbad
  have hmul := mul_le_mul_of_nonneg_left (hy _ horth (hat_self h)) ht0
  exact hs.not_ge ((add_le_add le_rfl hmul).trans (htest.trans
    (sqrt_le_sqrt (mul_le_mul_of_nonneg_left hbad
      (show 0 ≤ mass k + t^2 by positivity)))))
/-- A drift estimate alone covers the case without ties. -/
theorem of_drift (hd : 0 < mass k) (hr : 0 ≤ r) (ht : r ≤ t) (hy : Y ≤ 0)
    (hs : √((mass k + t^2) * (2/π+rate (mass k))) < F (vec k) + t * Y)
    (hb : ∀ v, dot (vec k) v = 0 → dot v v = 1 → Y ≤ drift k v) : Stable k r := by
  apply radial hd hr ht (fun _ => hy) hs
  intro v ho hu
  exact (hb v ho hu).trans (le_add_of_nonneg_right
    (Ex_nonneg fun x => by split <;> positivity))
end
end Gap.Halfspace.Two.Test

namespace Gap.Halfspace.Two.Test
open Real
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {v : Fin n → ℝ} {f : Cube n → ℝ}
variable {r t g h u a : ℝ}
/-- Quartic certificate for any signed block, with any number of free signs.
The test radius t, threshold g and all auxiliary parameters are independent
of the profile and can be chosen by the caller. -/
theorem stable (hd : 0 < mass k) (hp : 0 < prob k) (hr : 0 ≤ r) (ht : r ≤ t)
    (hs : √((mass k + t^2)*(2/π+rate (mass k))) < F (vec k) + t*(prob k*g))
    (hh : 0 < h) (hu : 0 < u) (ha : a ≤ 1) (hf : ∀ x, |f x| ≤ a)
    (hq : ∀ v, dot (vec k) v = 0 → 0 < dot v v →
      0 < quartic g u h (coeff a h) (dot v v) (drift k v / prob k - aux k f v)
        (moment k v 2) (moment k v 4)) : Stable k r := by
  apply radial hd hr ht (fun hstrict => (hp.ne' (prob_zero hstrict)).elim) hs
  intro v ho hv
  have hb := of_quartic hh hu ha hf hv (hq v ho (by rw [hv]; norm_num))
  have hl := (add_le_add le_rfl (neg_le_abs (drift k v / prob k))).trans hb.le
  unfold absMean Halfspace.Two.Test.cond at hl
  rw [← sub_eq_add_neg, sub_le_iff_le_add, ← add_div, le_div_iff₀ hp] at hl
  linarith only [hl]
end
end Gap.Halfspace.Two.Test

namespace Gap.Halfspace.Two.Test
open Finset Real
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {v d : Fin n → ℝ} {f : Cube n → ℝ}
theorem stable_of_charge {r t g h u b z c : ℝ} {a : Weights n} {q : Gram n} {R : Three n}
    (hd : 0 < mass k) (hp : 0 < prob k) (hr : 0 ≤ r) (ht : r ≤ t)
    (hs : √((mass k + t^2)*(2/π+rate (mass k))) < F (vec k) + t*(prob k*g))
    (hh : 0 < h) (hu : 0 < u) (hb : b ≤ 1) (hf : ∀ x, |f x| ≤ b)
    (hdr : dot (residual k f c) (residual k f c) ≤ u^2)
    (hz : 0 < z) (hc : checkRows a q = true)
    (he : sym (gramReal q z) =
      sym (directTensor k (g+u/2) u h (coeff b h) 0 + shift (vec k) R)) : Stable k r := by
  apply stable hd hp hr ht hs hh hu hb hf
  intro v ho hv
  rw [← residual_dot c ho]
  obtain ⟨ha, hq, hn, hdiag⟩ := rows_of_check hz hc
  have hpos := quartic_of_rows v he ha hq hn hdiag ho hv
  rw [dot_zero_left] at hpos
  exact hpos.trans_le (quartic_charge hu hdr)
end
end Gap.Halfspace.Two.Test

namespace Gap.Halfspace.Two.Test
open Real
variable {n : ℕ} {w : Fin n → ℕ} {g : Groups}
noncomputable section
private lemma threshold {d m z b t r y L : ℝ} (hd : 0 ≤ d) (hL : L ≤ 2*10^14/314159265358979) (hb : 0 < b) (ht : 0 < t)
    (hr : 0 < m*t^2+r*z*y)
    (hc : 2 * 100000000000000 * (d*t^2+r^2) * (b*t)^2 <
      314159265358979 * (m*t^2+r*z*y)^2) :
    √((d + (r/t)^2)*L) < m/b + r/t*(z/b*(y/t)) := by
  have hs : m/b + r/t*(z/b*(y/t)) = (m*t^2+r*z*y) / (b*t^2) := by
    field_simp
  rw [hs]
  apply (Real.sqrt_lt' (by positivity)).mpr
  refine (mul_le_mul_of_nonneg_left hL (by positivity)).trans_lt ?_
  field_simp
  linarith only [hc]
structure Valid (w : Fin n → ℕ) (g : Groups) (p : Plan) : Prop where
  even : total g = 2 * center g
  count_pos : 0 < count g
  scale_pos : 0 < p.scale
  mass_pos : 0 < mass (block w)
  prob_pos : 0 < prob (block w)
  rad : 0 ≤ p.r
  height : 0 < p.h
  drift : 0 < p.u
  slope : √((mass (block w) + p.r^2)*(2/π+rate (mass (block w)))) <
    F (vec (block w)) + p.r*(prob (block w)*p.y)
  err : ∃ c, dot (residual (block w) 0 c) (residual (block w) 0 c) ≤ p.u^2
theorem valid {p : Plan} (hw : Matches w g) (hc : guard g p = true) : Valid w g p := by
  obtain ⟨he,hd,hz,ht,hr,hh,hu,hv,hs,hc⟩ := of_decide_eq_true hc
  refine ⟨he,hz,ht,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hw.energy_eq]; positivity
  · rw [hw.prob_eq he]; positivity
  · unfold Plan.r; positivity
  · unfold Plan.h; positivity
  · unfold Plan.u; positivity
  · rw [hw.energy_eq, hw.first_eq he, hw.prob_eq he]
    unfold rhs at hv hs
    exact threshold (by positivity) (level_le _) (by positivity) (by positivity) (by exact_mod_cast hv) (by exact_mod_cast hs)
  · refine ⟨(first g : ℝ) / (energy g * (count g : ℝ)), ?_⟩
    rw [hw.err_eq he hd hz, Plan.u, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    rw [← mul_pow, ← mul_assoc]
    exact_mod_cast hc
end
end Gap.Halfspace.Two.Test

namespace Gap.Halfspace.Two.Test
open Real
variable {n : ℕ} {k : Fin n → ℤ} {w : Fin n → ℕ} {g : Groups}
noncomputable section
structure LightBounds (k : Fin n → ℤ) (z y : ℝ) : Prop where
  pos : 0 < mass k
  nonzero : 0 < prob k
  mass_lower : z ≤ normFactor k * prob k
  threshold : ∀ v, dot (vec k) v = 0 → dot v v = 1 →
    normFactor k * √((mass k + 0.70^2)*(2/π+rate (mass k))) <
      normFactor k * F (vec k) + 0.70 * (normFactor k * drift k v + y)
theorem low_of_failure {z y : ℝ} (h : LightBounds k z y) (hf : ¬ Stable k 0.70) :
    ∃ v, Low k v y := by
  unfold Stable at hf
  push Not at hf
  obtain ⟨w,ho,hw,hs,hbad⟩ := hf
  have hn : w ≠ 0 := by
    rintro rfl
    rw [add_zero] at hs
    exact h.nonzero.ne' (prob_zero hs)
  have hp := hat_pos hn
  have hd : √(dot w w) ≤ 0.70 := (sqrt_le_iff).mpr ⟨by norm_num, hw⟩
  have he : √(dot w w) • hat w = w := by
    rw [hat, smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  refine ⟨hat w, ?_, hat_self hn, ?_, ?_⟩
  · rw [hat, dot_smul_right, ho, mul_zero]
  · intro x hx hv
    apply hs x
    rw [lin_add, hx, zero_add, ← he, lin_smul, hv, mul_zero]
  · intro u hu hu' ha
    have ht := switch_test hp hd le_rfl (by rwa [he]) ha hu hu'
    rw [he] at ht
    have hl := ht.trans (sqrt_le_sqrt (mul_le_mul_of_nonneg_left hbad
      (show 0 ≤ mass k + 0.70^2 from by have := h.pos; positivity)))
    have hh := (mul_le_mul_of_nonneg_left hl (norm_pos h.pos).le).trans_lt (h.threshold u hu hu')
    rw [show support (vec k) (hat w) u =
      drift k u + ties k (fun x => Real.sign (lin (hat w) x) * lin u x) from rfl] at hh
    unfold tied
    linarith only [hh]
end
end Gap.Halfspace.Two.Test

namespace Gap.Halfspace.Two.Test
open Real
variable {n : ℕ} {w : Fin n → ℕ} {g : Groups}
private lemma lower' {x a b d t : ℝ} (hb : 0 < b) (hd : 0 < d) (ht : 0 < t)
    (ha : 0 ≤ a/b)
    (hl : 2 * 10^14 * (x*b)^2 ≤ 314159265358979 * d * (a*t)^2) :
    x/t ≤ (1-4e-16) * (√(π*d/2) * (a/b)) := by
  have hπ : (314159265358979 : ℝ) ≤ (1-4e-16)^2 * (10^14 * π) := by linarith [pi_gt_d20]
  have hh := hl.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hπ hd.le)
    (sq_nonneg _))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, sq_sqrt (by positivity)]
  field_simp
  linarith only [hh]

private lemma target {d t m v y : ℝ} (hd : 1 ≤ d) (ht : 0 < t)
    (hq : 0 < 10*m+7*(y-v)) (hs : d*(100*d+49)*t^2 < (10*m+7*(y-v))^2) :
    √(π*d/2) * √((d + 0.70^2)*(2/π+rate d)) < m/t + 3.5e-16*d + 0.70 * (-(v/t) + y/t) := by
  have hB : 0 < (10*m+7*(y-v)) / (10*t) := by positivity
  rw [show m/t + 3.5e-16*d + 0.70 * (-(v/t) + y/t) = (10*m+7*(y-v)) / (10*t) + 3.5e-16*d by ring]
  have h1 : d*(d+0.49) < ((10*m+7*(y-v)) / (10*t))^2 := by
    rw [div_pow, lt_div_iff₀ (by positivity)]; linarith only [hs]
  set B := (10*m+7*(y-v)) / (10*t)
  have h2 : d ≤ B := le_of_sq_le_sq (by nlinarith only [h1,hd]) hB.le
  have hr := rate_small hd
  have hr' : rate d * d^2 ≤ 1e-16 := (le_div_iff₀ (by positivity)).mp hr
  have hr0 := (rate_pos d).le
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
  have e : π*d/2*((d+0.70^2)*(2/π+rate d)) = d*(d+0.49) + π/2*(d^2+0.49*d)*rate d := by
    field_simp; ring
  rw [e]
  have h3 : π/2*(d^2+0.49*d)*rate d ≤ 2*(1.49*1e-16) := by
    have h4 : (d^2+0.49*d)*rate d ≤ 1.49*1e-16 := by
      nlinarith only [hr',hr0,hd,mul_nonneg hr0 (by nlinarith only [hd] : 0 ≤ d^2-d)]
    have h5 : 0 ≤ (d^2+0.49*d)*rate d := by positivity
    nlinarith only [h4,h5,pi_le_four]
  nlinarith only [h1,h2,h3,hd,mul_le_mul_of_nonneg_left h2 (by linarith : (0:ℝ) ≤ d)]

/-- A nonzero block of whole numbers has mass at least one. -/
lemma one_le_mass {n : ℕ} {k : Fin n → ℤ} (hd : 0 < mass k) : 1 ≤ mass k := by
  rw [Full.mass_nat] at hd ⊢
  exact_mod_cast hd

theorem light_valid {p : LightPlan} (hw : Matches w g) (hc : lightGuard g p = true) :
    LightBounds (block w) (p.z / (p.t : ℝ)) (p.y / (p.t : ℝ)) := by
  obtain ⟨he,hd,hz,ht,h₁,h₂,hv,h₃,hq,hs⟩ := of_decide_eq_true hc
  unfold lowerCheck at h₁ h₂
  have hd' : 0 < (energy g : ℝ) := by exact_mod_cast hd
  have ht' : 0 < (p.t : ℝ) := by exact_mod_cast ht
  have hb : 0 < (2:ℝ)^size g := by positivity
  refine ⟨by rw [hw.energy_eq]; exact hd', by rw [hw.prob_eq he]; positivity, ?_, ?_⟩
  · rw [normFactor, hw.energy_eq, hw.prob_eq he]
    exact lower hb hd' ht' (by positivity) (by exact_mod_cast h₁)
  · intro u ho hu
    have hf : 0 ≤ (first g : ℝ) / 2^size g := by
      rw [← hw.first_eq he]; exact Ex_nonneg fun _ => abs_nonneg _
    have hm := lower' (x := p.m) hb hd' ht' hf (by exact_mod_cast h₂)
    have hv' := upper (x := p.v) hb hd' ht' (by positivity)
      (drift_sq hw he hd hz ho hu) (by exact_mod_cast h₃)
    rw [normFactor, hw.energy_eq, hw.first_eq he]
    have hone : (1:ℝ) ≤ energy g := by exact_mod_cast hd
    have hz : √(energy g:ℝ)/√2 ≤ (first g:ℝ)/2^size g := by
      rw [← hw.first_eq he,← hw.energy_eq]
      exact szarek _
    have hn' : (0.875:ℝ)*energy g ≤ √(π*energy g/2)*((first g:ℝ)/2^size g) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hz (sqrt_nonneg _))
      rw [← sqrt_div (by positivity),← sqrt_mul (by positivity)]
      apply le_sqrt_of_sq_le
      nlinarith only [pi_gt_d4,mul_pos hd' hd']
    refine (target (m := p.m) (v := p.v) (y := p.y) hone ht' ?_ ?_).trans_le
      (add_le_add (by linarith only [hm,hn']) (mul_le_mul_of_nonneg_left (add_le_add hv' le_rfl) (by norm_num)))
    · exact_mod_cast hq
    · exact_mod_cast hs
end Gap.Halfspace.Two.Test

namespace Gap.Halfspace.Two.Test
open Real intervalIntegral
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {f : ℝ → ℝ} {x z J B : ℝ}
lemma target_upper (hd : 0 < mass k) {t : ℝ} (ht : 0.1 ≤ t) :
    normFactor k * √((mass k+t^2)*(2/π+rate (mass k))) ≤ mass k + t^2/2 := by
  have h1 := one_le_mass hd
  apply le_of_sq_le_sq _ (by positivity)
  have hr0 := (rate_pos (mass k)).le
  rw [mul_pow,norm_sq hd,sq_sqrt (by positivity)]
  have hr' : rate (mass k) * mass k^2 ≤ 1e-16 := (le_div_iff₀ (by positivity)).mp (rate_small h1)
  generalize mass k = d at *
  have e : π*d/2*((d+t^2)*(2/π+rate d)) = d*(d+t^2) + π/2*(d^2+d*t^2)*rate d := by
    field_simp
  rw [e]
  have h3 : π/2*(d^2+d*t^2)*rate d ≤ 2*((1+t^2)*1e-16) := by
    have h4 : (d^2+d*t^2)*rate d ≤ (1+t^2)*1e-16 := by
      nlinarith only [hr',mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hr'),
        mul_nonneg (mul_nonneg hr0 (by nlinarith only [h1] : 0 ≤ d^2-d)) (sq_nonneg t)]
    have h5 : 0 ≤ (d^2+d*t^2)*rate d := by positivity
    nlinarith only [h4,h5,pi_le_four]
  have h6 : 0.01 ≤ t^2 := by nlinarith only [ht]
  nlinarith only [h3,h6,mul_nonneg (sub_nonneg.mpr h6) (sub_nonneg.mpr h6)]

lemma uniform_test (hd : 162 ≤ mass k) (he : EvenForm k)
    (hz : 0 < z) (hj : 0 ≤ J) (hb : 0 ≤ B)
    (hshift : ∀ v, dot (vec k) v = 0 → dot v v = 1 → shifted k v z ≤ J)
    (hdrift : ∀ v, dot (vec k) v = 0 → dot v v = 1 → -B ≤ bracket k (driftIntegrand k v))
    (hgain : 0.496 + 0.70/(0.725*z)*J + 0.70*B <
      bracket k (combined k (0.70/(0.725*z)))) : Stable k 0.70 := by
  have hp : 0 < mass k := by linarith
  have hn := norm_pos hp
  let Y := ((normFactor k * prob k - J)/(0.725*z) - B)/normFactor k
  refine radial (Y := Y) hp (by norm_num) le_rfl ?_ ?_ ?_
  · intro h
    unfold Y
    rw [prob_zero h,mul_zero,zero_sub]
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr ((div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)).trans hb))
      hn.le
  · apply lt_of_mul_lt_mul_left _ hn.le
    apply lt_of_le_of_lt (target_upper hp (by norm_num))
    have h := combined_lower hd he (0.70/(0.725*z))
    have hy : normFactor k * (0.70 * Y) =
        0.70/(0.725*z)*(normFactor k * prob k-J) - 0.70*B := by
      unfold Y
      field_simp
    rw [mul_add,hy]
    linarith only [h,hgain]
  intro v ho hv
  have hu := tied_mono (k := k) fun x _ => simple_minorant (z*lin v x)
  simp only [abs_mul,abs_of_pos hz,← mul_assoc] at hu
  rw [tied_sub,tied_mul] at hu
  change normFactor k * prob k - shifted k v z ≤ 0.725*z * tied k (fun x => |lin v x|) at hu
  have hy := (div_le_iff₀ (show 0 < 0.725*z by positivity)).mpr
    (show normFactor k * prob k - J ≤ tied k (fun x => |lin v x|) * (0.725*z) by
      linarith only [hu,hshift v ho hv])
  have ht := hdrift v ho hv
  rw [(drift_inversion he v).normalize] at ht
  unfold Y
  rw [div_le_iff₀ hn]
  unfold tied at hy
  linarith only [ht,hy]
end
end Gap.Halfspace.Two.Test

namespace Gap.Halfspace.Two.Test
open Real Finset
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {v : Fin n → ℝ} {R Q J K y : ℝ}
theorem middle_test (hd : 162 ≤ mass k) (hl : 2.1 ≤ R) (hr : R ≤ 4.2)
    (hb : MiddleBounds k R Q)
    (hj : ∀ v, dot (vec k) v = 0 → dot v v = 1 → shifted k v 0.6 ≤ J)
    (hk : ∀ v, dot (vec k) v = 0 → dot v v = 1 → shifted k v 2.05 ≤ K)
    (hy : 0.519*y ≤ 1.2-J-0.2*K)
    (hs : (0.710-y)*mass k + 0.365*√Q + 5 < 0.116*((R-1)*mass k)) :
    Stable k 0.70 := by
  have hp : 0 < mass k := by linarith
  have hn := norm_pos hp
  let Y := (y-1.16*R/mass k-0.00005-(0.365*√Q/mass k+0.0006))/normFactor k
  refine radial (Y := Y) hp (by norm_num) le_rfl ?_ ?_ ?_
  · intro h
    have hm := hb.lower
    rw [prob_zero h,mul_zero] at hm
    have hx : 0.5*R/mass k ≤ 0.1 := (div_le_iff₀ hp).mpr (by linarith)
    linarith only [hx,hm]
  · apply lt_of_mul_lt_mul_left _ hn.le
    apply lt_of_le_of_lt (target_upper hp (by norm_num))
    rw [mul_add,mul_left_comm (normFactor k) _ Y]
    unfold Y
    rw [mul_div_cancel₀ _ hn.ne']
    have he : 0.710-y + 0.365*√Q/mass k + 5/mass k < 0.116*(R-1) := by
      field_simp
      linarith only [hs]
    have ht : 1.16*R/mass k ≤ 5/mass k := div_le_div_of_nonneg_right (by linarith) hp.le
    linarith only [hb.mean,he,ht,hl]
  intro v ho hv
  have he := double_shift hp (by linarith : 0 ≤ R) hb.lower (hj v ho hv) (hk v ho hv) hy
  unfold tied at he
  unfold Y
  rw [div_le_iff₀ hn]
  linarith only [he,(abs_le.mp (hb.drift v ho hv)).1]
end
end Gap.Halfspace.Two.Test

namespace Gap.Halfspace.Two.Test
open Real Finset intervalIntegral
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {R : ℝ}
lemma SparseData.few_strict (h : SparseData k R 400 2) (hn : Strict (vec k)) :
    Stable k 0.70 := by
  have hp := h.pos
  have hq : odds k ≤ 6 := by exact_mod_cast (show (odds k:ℝ) ≤ 6 by linarith only [h.few])
  have hl : 3.985 ≤ R := h.lower (by norm_num) (by norm_num)
  have ht : Physical k 0.027 := physical_six (by linarith only [h.cutoff]) hq
    (h.fourth.le.trans (mul_le_mul_of_nonneg_right h.hi hp.le))
  have hg := h.sparse_mean ht (by norm_num : (0:ℝ) ≤ 1.027) (by norm_num) (by norm_num)
    (zero_mean_tail h.cutoff h.even) (h.central_mean (by norm_num) (by norm_num))
  have hm := combined_lower (by linarith only [h.large]) h.even 1.027
  rw [prob_zero hn] at hm
  have he := norm_pos hp
  refine of_drift (Y := -0.85/normFactor k) hp (by norm_num) le_rfl
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) he.le) ?_ ?_
  · apply lt_of_mul_lt_mul_left _ he.le
    refine (target_upper hp (by norm_num)).trans_lt ?_
    rw [mul_add,mul_left_comm (normFactor k),mul_div_cancel₀ _ he.ne']
    linarith only [hg,hm,hl]
  intro v ho hv
  have hd : √(mass k)*|∫ t in (0:ℝ)..0.4, driftIntegrand k v t| ≤
      (0.218+0.052+0.0045)*area := by
    apply h.central_cost (W := 4.015) (s := 0.106) (c := 0.945) h.hi _ _ _ _ _ _ _ _ _ _ ho hv
    all_goals norm_num
  have ha := h.sparse_drift ht hv (by norm_num) (zero_drift_tail h.cutoff h.even hv) hd
  rw [(drift_inversion h.even v).normalize] at ha
  rw [div_le_iff₀ he,mul_comm]
  linarith only [ha]
lemma stable_half (hq : odds k = 0) (h : Stable (halfBlock k) 0.35) : Stable k 0.70 := by
  intro w ho hw hf
  rw [half_vec hq,dot_smul_left] at ho
  have he : (0.5:ℝ) • (vec k+w) = vec (halfBlock k)+(0.5:ℝ) • w := by
    rw [half_vec hq,smul_add,smul_smul,show (0.5:ℝ)*2 = 1 by norm_num,one_smul]
  rw [← W_smul _ (by norm_num : (0:ℝ) < 0.5),he]
  have hm : rate (mass k) ≤ rate (mass (halfBlock k)) := by
    apply rate_anti
    rw [half_mass hq]
    linarith only [show 0 ≤ mass (halfBlock k) from dot_self_nonneg _]
  refine (add_le_add le_rfl hm).trans_lt ?_
  apply h
  · rw [dot_smul_right]; linarith only [ho]
  · rw [dot_smul_left,dot_smul_right]; linarith only [hw]
  rw [← he]
  intro x
  rw [lin_smul]
  exact mul_ne_zero (by norm_num) (hf x)
end
end Gap.Halfspace.Two.Test

namespace Gap.Halfspace.Two.Test
open Real Finset
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {b v : Fin n → ℝ} {R B : ℝ}
lemma OddPair.switch (a : OddPair k b) (h : SparseData k R 800 2)
    (hd : ∀ u, dot (vec k) u = 0 → dot u u = 1 →
      -B ≤ bracket k (driftIntegrand k u))
    (hm : 0.61225+0.85/(0.725*1.3)*(1.06*0.481)+0.85*B <
      bracket k (combined k (0.85/(0.725*1.3)))) : Stable k 0.70 := by
  let Y := ((normFactor k*prob k-1.06*0.481)/(0.725*1.3)-B)/normFactor k
  have hn : 0 < length k b := by linarith only [a.length_min h]
  have hp := norm_pos h.pos
  have he : √((mass k+0.85^2)*(2/π+rate (mass k))) < F (vec k)+0.85*Y := by
    apply lt_of_mul_lt_mul_left _ hp.le
    refine (target_upper h.pos (by norm_num)).trans_lt ?_
    have hc := combined_lower (by linarith only [h.large] : 162 ≤ mass k)
      h.even (0.85/(0.725*1.3))
    unfold Y
    rw [mul_add,mul_left_comm (normFactor k),mul_div_cancel₀ _ hp.ne']
    rw [show (0.725:ℝ)*1.3 = 377/400 by norm_num,div_div_eq_mul_div] at hc hm ⊢
    linarith only [hc,hm]
  have hy (u : Fin n → ℝ) (hu : dot u u = 1) (ho : dot (vec k) u = 0)
      (hb : dot (direction k b) u = 0) : Y ≤ G.slope (vec k) u := by
    have hh := hd u ho hu
    rw [(drift_inversion h.even u).normalize] at hh
    have ht := a.lift h ho hu hb
    unfold Y
    rw [slope_ties,div_le_iff₀ hp]
    rw [show (0.725:ℝ)*1.3 = 377/400 by norm_num,div_div_eq_mul_div]
    linarith only [ht,hh]
  intro w ho hw hf
  have hw' : w ≠ 0 := by
    intro hz
    obtain ⟨x,hx⟩ := a.tie
    rw [hz,add_zero] at hf
    exact hf x hx
  have hu : √(dot w w) • hat w = w := by
    rw [hat,smul_smul,mul_inv_cancel₀ (hat_pos hw').ne',one_smul]
  have ha : dot (vec k) (hat w) = 0 := by rw [hat,dot_smul_right,ho,mul_zero]
  have hs : √(dot w w) ≤ 0.70 := sqrt_le_iff.mpr ⟨by norm_num,hw⟩
  have ht := null_switch_L (H := vec k) (N := direction k b) (ρ := 0.64) (t := 0.85)
    (by rw [direction_unit hn]; norm_num) (direction_perp h.pos b) a.tie
    (by norm_num) (by norm_num) (by norm_num) (a.switch_bound h) hy he
    (hat w) (√(dot w w)) (hat_self hw') ha (hat_pos hw') (by linarith only [hs]) (by rwa [hu])
  rwa [hu] at ht
end
end Gap.Halfspace.Two.Test

namespace Gap.Halfspace.Two.Test
open Real Finset
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {b l r c W : ℝ}
namespace LowData
variable (h : LowData k b l)
include h
lemma light_bounds (hc : 0 < c) (hu : c^2 ≤ mass k-b^2) (r : ℝ) {p y : ℝ}
    (hp : 0 < p) (hz : p ≤ 1-(1+l)/mass k/2-0.00002)
    (hy : 0.49602 - 0.0814*l + 0.70*(driftCost k r c + 0.00002) < 0.70*y) :
    LightBounds k p y := by
  have hd := h.pos
  have hm := hz.trans h.low_mass
  refine ⟨hd,pos_of_mul_pos_right (hp.trans_le hm) (norm_pos hd).le,hm,?_⟩
  intro v ho hv
  refine lt_of_le_of_lt (target_upper hd (by norm_num)) ?_
  linarith only [hy,h.low_mean,(abs_le.mp (h.low_drift ho hv hc hu r)).1]
end LowData
end
end Gap.Halfspace.Two.Test

namespace Gap.Halfspace.Two.Test.Full
open Finset Real
noncomputable section
variable {n : ℕ} {w : Fin n → ℕ} {g : Groups} {z J e : ℝ}
theorem shift_stable (hw : Matches w g) (he : total g = 2*center g)
    (hd : 0 < energy g) (hN : 0 < count g) (hz : 0 < z) (he₀ : 0 ≤ e)
    (herr : (errSq g : ℝ) ≤ e^2)
    (hs : ∀ v, dot (vec (block w)) v = 0 → dot v v = 1 → shifted (block w) v z ≤ J)
    (hc : (energy g : ℝ) + 0.245 + 0.70/(0.725*z)*J <
      normFactor (block w) * ((first g : ℝ)/2^size g + 0.70/(0.725*z)*((count g : ℝ)/2^size g) -
        0.70*(e/((energy g : ℝ)*2^size g)))) : Stable (block w) 0.70 := by
  let k := block w
  have hm : mass k = energy g := hw.energy_eq
  have hd' : 0 < (energy g : ℝ) := by exact_mod_cast hd
  have hp : 0 < mass k := by rw [hm]; exact hd'
  have hn := norm_pos hp
  have hprob : prob k = (count g : ℝ)/2^size g := hw.prob_eq he
  let q := e/((energy g : ℝ)*2^size g)
  let Y := -q + (normFactor k * prob k - J)/(0.725*z)/normFactor k
  refine radial (Y := Y) hp (by norm_num) le_rfl ?_ ?_ ?_
  · intro h
    have h₀ := prob_zero h
    rw [hprob] at h₀
    exact absurd h₀ (by positivity)
  · apply lt_of_mul_lt_mul_left _ hn.le
    apply lt_of_le_of_lt (target_upper hp (by norm_num))
    have hy : normFactor k * (0.70*Y) =
        0.70/(0.725*z)*(normFactor k * prob k-J) - normFactor k*(0.70*q) := by
      unfold Y
      field_simp
      ring
    rw [mul_add,hy,hw.first_eq he,hm,hprob]
    linarith only [hc]
  intro v ho hv
  have hu := tied_mono (k := k) fun x _ => simple_minorant (z*lin v x)
  simp only [abs_mul,abs_of_pos hz,← mul_assoc] at hu
  rw [tied_sub,tied_mul] at hu
  change normFactor k * prob k - shifted k v z ≤ 0.725*z * tied k (fun x => |lin v x|) at hu
  have hy := (div_le_iff₀ (show 0 < 0.725*z by positivity)).mpr
    (show normFactor k * prob k - J ≤ tied k (fun x => |lin v x|) * (0.725*z) by
      linarith only [hu,hs v ho hv])
  have h₁ : (normFactor k * prob k - J)/(0.725*z)/normFactor k ≤
      ties k (fun x => |lin v x|) := by
    rw [div_le_iff₀ hn]
    unfold tied at hy
    linarith only [hy]
  have h₂ : -q ≤ drift k v := by
    apply (abs_le.mp (abs_le_of_sq_le_sq _ (by unfold q; positivity : 0 ≤ q))).1
    refine (list_drift_sq hw he hd ho hv).trans ?_
    unfold q
    rw [div_pow]
    gcongr
  exact add_le_add h₂ h₁
end
end Gap.Halfspace.Two.Test.Full

namespace Gap.Halfspace.Two.Test
open Real
variable {n : ℕ} {w : Fin n → ℕ} {g : Groups} {k : Fin n → ℤ}
private lemma mix_threshold {d m t b y L : ℝ} (hd : 0 ≤ d) (hL : L ≤ 2*10^14/314159265358979) (ht : 0 < t) (hb : 0 < b)
    (hr : 0 < 10*m*t^2+7*y)
    (hc : 2*10^14*(100*d+49)*(b*t^2)^2 < 314159265358979*(10*m*t^2+7*y)^2) :
    √((d+0.70^2)*L) < m/b + 0.70 * (y / (b*t^2)) := by
  have he : m/b + 0.70 * (y / (b*t^2)) = (10*m*t^2+7*y)/(10*b*t^2) := by
    field_simp; ring
  rw [he]
  apply (Real.sqrt_lt' (by positivity)).mpr
  refine (mul_le_mul_of_nonneg_left hL (by positivity)).trans_lt ?_
  field_simp
  linarith only [hc]
variable {c : Mix}
lemma mix_threshold_row (hw : Matches w g) (hc : Mix.check g c = true) :
    √((mass (block w)+0.70^2)*(2/π+rate (mass (block w)))) <
      F (vec (block w)) + 0.70 * ((c.budget g:ℝ)/(2^size g * (c.T:ℝ)^2)) := by
  obtain ⟨he,_,_,ht,_,_,_,_,hr,hs⟩ := of_decide_eq_true hc
  rw [hw.energy_eq,hw.first_eq he]
  exact mix_threshold (by positivity) (level_le _) (by positivity) (by positivity) (by exact_mod_cast hr) (by exact_mod_cast hs)
theorem checked_mix {p : MixCert} (hw : Matches (fun i => (k i).natAbs) g)
    (hc : mixCheck g p = true) : Stable k 0.70 := by
  obtain ⟨hm,hq⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨he,hd,hz,ht,_⟩ := of_decide_eq_true hm
  apply reflect_stable
  have hp : 0 < prob (block fun i => (k i).natAbs) := by rw [hw.prob_eq he]; positivity
  apply radial (by rw [hw.energy_eq]; positivity) (by norm_num) le_rfl
    (fun hs => (hp.ne' (prob_zero hs)).elim) (mix_threshold_row hw hm)
  intro v ho hv
  apply mix_support hw hm ho hv
  rcases Bool.or_eq_true_iff.mp hq with h|h
  · have hy := of_decide_eq_true h
    refine le_trans (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hy) (by positivity)) ?_
    exact div_nonneg (Ex_nonneg fun x => by split <;> positivity) hp.le
  have h' := checked_moment hw h ho hv
  simpa only [MixCert.plan,Plan.y,Plan.u,Int.cast_zero,zero_div,add_zero] using h'.le
end Gap.Halfspace.Two.Test

namespace Gap.Halfspace.Two.Test
theorem checked_custom {n : ℕ} {k : Fin n → ℤ} {g : Groups} {p : MixCert} {d : CubicData}
    (hw : Matches (fun i => (k i).natAbs) g) (hc : customCheck g p d = true) :
    Stable k 0.70 := by
  obtain ⟨hm,hq⟩ := Bool.and_eq_true_iff.mp hc
  have hv := valid hw (Bool.and_eq_true_iff.mp hq).1
  apply reflect_stable
  apply radial hv.mass_pos (by norm_num) le_rfl
    (fun hs => (hv.prob_pos.ne' (prob_zero hs)).elim) (mix_threshold_row hw hm)
  intro v ho hu
  apply mix_support hw hm ho hu
  have h := checked_moment hw hq ho hu
  simpa only [MixCert.plan,Plan.y,Plan.u,Int.cast_zero,zero_div,add_zero] using h.le
end Gap.Halfspace.Two.Test

namespace Gap.Halfspace.Two.Test
open Finset Real
variable {n : ℕ} {w : Fin n → ℕ} {g : Groups} {k : Fin n → ℤ}
private lemma drift_cmp {d m t u M b L : ℝ} (hd : 0 ≤ d) (hL : L ≤ 2*10^14/314159265358979) (ht : 0 < t) (hb : 0 < b)
    (ha : 0 < M * 1000 * t - m * u)
    (hc : 2 * 10^14 * (d * 1000^2 + m^2) * (b * t)^2 <
      314159265358979 * (M * 1000 * t - m * u)^2) :
    √((d + (m / 1000)^2) * L) < M/b + m/1000 * (-(u / (t*b))) := by
  have he : M/b + m/1000 * (-(u / (t*b))) =
      (M * 1000 * t - m * u) / (1000*t*b) := by field_simp; ring
  rw [he]
  apply (Real.sqrt_lt' (by positivity)).mpr
  refine (mul_le_mul_of_nonneg_left hL (by positivity)).trans_lt ?_
  field_simp
  linarith only [hc]
theorem stable_drift {m : ℕ} {t u : ℤ} (hw : Matches w g)
    (hc : driftGuard g m t u = true) : Stable (block w) ((m : ℝ)/1000) := by
  unfold driftGuard at hc
  obtain ⟨he,hd,ht,hu,herr,ha,hcmp⟩ := of_decide_eq_true hc
  have hd' : 0 < (energy g : ℝ) := by exact_mod_cast hd
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have hu' : 0 ≤ (u : ℝ) := by exact_mod_cast hu
  apply of_drift (by rw [hw.energy_eq]; exact hd') (by positivity) le_rfl
    (Y := -((u:ℝ)/(t*2^size g))) (by exact neg_nonpos.mpr (by positivity))
  · rw [hw.first_eq he, hw.energy_eq]
    exact drift_cmp (by positivity) (level_le _) ht' (by positivity) (by exact_mod_cast ha) (by exact_mod_cast hcmp)
  intro v ho hv
  apply neg_le.mp
  apply le_of_sq_le_sq _ (by positivity)
  rw [neg_sq]
  refine (list_drift_sq hw he hd ho hv).trans ?_
  rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity),mul_pow,mul_pow,← mul_assoc,
    ← mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast herr) (by positivity)
end Gap.Halfspace.Two.Test

namespace Gap.Halfspace.Two.Test
open Real Finset
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {w e u : Fin n → ℝ} {a b t q : ℝ}
theorem stable_off_direction {Y : ℝ} (hd : 0 < mass k)
    (he : dot e e = 1) (hp : dot (vec k) e = 0)
    (hz : ∀ x, lin (vec k) x = 0 → lin e x = 0)
    (hx : ∃ x, lin (vec k) x = 0)
    (ht : 0 < t) (hq : 0 ≤ q) (hc : 0.70^2 * (1 + (q*t)^2) ≤ t^2)
    (hs : ∀ x, lin (vec k) x ≠ 0 → |lin e x| ≤ q * |lin (vec k) x|)
    (hcmp : √((mass k+t^2)*(2/π+rate (mass k))) < F (vec k) + t*Y)
    (hy : ∀ u, dot (vec k) u = 0 → dot u u = 1 → dot e u = 0 →
      Y ≤ drift k u + ties k (fun x => |lin u x|)) : Stable k 0.70 := by
  intro w ho hw hf
  obtain ⟨a,b,u,hb,hh,hw',ho',hu,hperp⟩ := remove_dir he hp hz hx ho hw hf
  have htest := remove_bound ht hq hb (circle_cost ht hq hc hh) hz hs hw' ho' hu hf
  by_contra! hbad
  exact hcmp.not_ge ((add_le_add le_rfl (mul_le_mul_of_nonneg_left (hy u ho' hu hperp) ht.le)).trans
    (htest.trans (sqrt_le_sqrt (mul_le_mul_of_nonneg_left hbad
      (show 0 ≤ mass k + t^2 by positivity)))))
end
end Gap.Halfspace.Two.Test

namespace Gap.Halfspace.Two.Test
open Finset Real
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {b u : Fin n → ℝ} {t q D y : ℝ}
namespace PairData
variable (a : PairData b)
end PairData
theorem stable_pair (a : PairData b) (hb : IsPair b) (hd : 0 < mass k)
    (hd' : 0 < mass (a.merge k)) (hp : prob (a.merge k) = 2 * prob k)
    (hz : 0 < prob (a.merge k)) (hn : 0 < length k b)
    (hg : ∀ x, lin (vec k) x ≠ 0 → 2 ≤ |lin (vec k) x|)
    (ht : 0 < t) (hq : 0 ≤ q) (hc : 0.70^2 * (1+(q*t)^2) ≤ t^2)
    (hs : 1 + |dot (vec k) b| / mass k ≤ q * length k b)
    (hcmp : √((mass k+t^2)*(2/π+rate (mass k))) < F (vec k) + t*(prob k*y-D))
    (hD : ∀ u, dot (vec k) u = 0 → dot u u = 1 → dot b u = 0 → -D ≤ drift k u)
    (hy : ∀ v, dot (vec (a.merge k)) v = 0 → dot v v = 1 → y ≤ absMean (a.merge k) v) :
    Stable k 0.70 := by
  obtain ⟨x,hx,_⟩ := a.joint hz
  refine stable_off_direction hd (direction_unit hn) (direction_perp hd b) ?_ ⟨x,hx⟩
    ht hq hc ?_ hcmp ?_
  · intro x hx
    rw [direction_lin hx,a.all_cancel_on_ties hp x hx,mul_zero]
  · have h := direction_limited (r := 0.70*q) hd hn hb hg (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hs (by norm_num))
    intro x hx
    linarith only [h x hx]
  intro u ho hu hperp
  have hbu := direction_orth hn ho hperp
  linarith only [hD u ho hu hbu,a.lift_moment hd' hp ho hu hbu hy]
end
end Gap.Halfspace.Two.Test

namespace Gap.Halfspace.Two.Test
open Real Finset
private lemma pair_cmp {T t m p y v d b L : ℝ} (hd : 0 ≤ d) (hL : L ≤ 2*10^14/314159265358979) (ht : 0 < T) (hb : 0 < b)
    (hr : 0 < m*T^2+t*(p*y-v))
    (hc : 2*10^14*(d*T^2+t^2)*(b*T)^2 < 314159265358979 * (m*T^2+t*(p*y-v))^2) :
    √((d+(t/T)^2)*L) < m/b + t/T*(p/b*(y/T)-v/(T*b)) := by
  have h : m/b + t/T*(p/b*(y/T)-v/(T*b)) = (m*T^2+t*(p*y-v))/(b*T^2) := by
    field_simp
  rw [h]
  apply (Real.sqrt_lt' (by positivity)).mpr
  refine (mul_le_mul_of_nonneg_left hL (by positivity)).trans_lt ?_
  field_simp
  linarith only [hc]
set_option maxHeartbeats 800000 in
theorem checked_pair {n : ℕ} {k : Fin n → ℤ} {g : Groups} {c : PairCert}
    (hw : Matches (fun i => (k i).natAbs) g) (hc : listPairCheck g c = true) :
    Stable k 0.70 := by
  apply reflect_stable
  let w := fun i => (k i).natAbs
  obtain ⟨hg,hm⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hsrc,hdst,hs,hz,he,hd,hd',hp,hT,ht,hV,hQ,herr,hL,hc,hr,hsq⟩ := of_decide_eq_true hg
  obtain ⟨b,a,u,hb,hi,hj,ha,hs',hmerge,hu⟩ := matching_merge hw hsrc hdst hs hz
  have hv := valid hu (Bool.and_eq_true_iff.mp hm).1
  have hdw : 0 < mass (block w) := by rw [hw.energy_eq]; exact_mod_cast hd
  have hT' : 0 < (c.T:ℝ) := by exact_mod_cast hT
  have ht' : 0 < (c.t:ℝ) := by exact_mod_cast ht
  have hQ' : 0 ≤ (c.Q:ℝ) := by exact_mod_cast hQ
  have hdub : dot (vec (block w)) b = (c.I:ℝ) + c.s*c.J := by
    rw [pair_eval a ha hs']
    simp [vec,block,w,hi,hj]
  have hl := pair_length_cmp hdw (show 0 ≤ length (block w) b from sqrt_nonneg _)
    (pair_length hdw hb) hT' hQ' (by rw [hdub,hw.energy_eq]; exact_mod_cast hL)
  refine stable_pair (k := block w) (D := (c.V:ℝ)/(c.T*2^size g)) (y := (c.Y:ℝ)/c.T)
    (t := (c.t:ℝ)/c.T) (q := (c.Q:ℝ)/c.T) a hb hdw ?_ ?_ ?_ hl.1
    (block_gap (hw.total.trans he)) (by positivity) (by positivity)
    (pair_circle_cmp hT' (by exact_mod_cast hc)) hl.2 ?_ ?_ ?_
  · rw [hmerge,hu.energy_eq]; exact_mod_cast hd'
  · rw [hmerge,hu.prob_eq hv.even,hw.prob_eq he,← mul_div_assoc,
      div_eq_div_iff (by positivity) (by positivity)]
    exact_mod_cast hp
  · rw [hmerge]; exact hv.prob_pos
  · rw [hw.energy_eq,hw.first_eq he,hw.prob_eq he]
    exact pair_cmp (by positivity) (level_le _) hT' (by positivity) (by exact_mod_cast hr) (by exact_mod_cast hsq)
  · intro v ho hv' hbu
    exact projected_drift hw he a hb hi hj ha hs' hT hV herr ho hv' hbu
  · rw [hmerge]
    intro v ho hv'
    have h := checked_moment hu hm ho hv'
    simpa [Plan.y,Plan.u,PairCert.plan] using h.le
end Gap.Halfspace.Two.Test

namespace Gap.Halfspace.Two.Test
open Real
variable {n : ℕ} {w : Fin n → ℕ} {g : Groups} {k : Fin n → ℤ}
  {c : Mix} {p : LightPlan} {z y : ℝ}
lemma mixed_low (hw : Matches w g) (hc : Mix.check g c = true)
    (h : LightBounds (block w) z y) (hf : ¬ Stable (block w) 0.70) :
    ∃ v, Low (block w) v y ∧ absMean (block w) v < (c.Y:ℝ)/c.T := by
  unfold Stable at hf
  push Not at hf
  obtain ⟨u,ho,hu,hs,hbad⟩ := hf
  have hn : u ≠ 0 := by
    rintro rfl
    rw [add_zero] at hs
    exact h.nonzero.ne' (prob_zero hs)
  have hp := hat_pos hn
  have hd : √(dot u u) ≤ 0.70 := (sqrt_le_iff).mpr ⟨by norm_num, hu⟩
  have he : √(dot u u) • hat u = u := by
    rw [hat,smul_smul,mul_inv_cancel₀ hp.ne',one_smul]
  have hv : dot (vec (block w)) (hat u) = 0 := by rw [hat,dot_smul_right,ho,mul_zero]
  have htest (v : Fin n → ℝ) (h₁ : dot (vec (block w)) v = 0) (h₂ : dot v v = 1)
      (ha : Safe 0.70 (vec (block w)) (hat u) v) :
      F (vec (block w)) + 0.70 * support (vec (block w)) (hat u) v ≤
        √((mass (block w) + 0.70^2) * (2/π+rate (mass (block w)))) := by
    have ht := switch_test hp hd le_rfl (by rwa [he]) ha h₁ h₂
    rw [he] at ht
    exact ht.trans (sqrt_le_sqrt (mul_le_mul_of_nonneg_left hbad
      (show 0 ≤ mass (block w) + 0.70^2 from by have := h.pos; positivity)))
  refine ⟨hat u,⟨hv,hat_self hn,?_,?_⟩,?_⟩
  · intro x hx hzero
    apply hs x
    rw [lin_add,hx,zero_add,← he,lin_smul,hzero,mul_zero]
  · intro v h₁ h₂ ha
    have hh := (mul_le_mul_of_nonneg_left (htest v h₁ h₂ ha)
      (norm_pos h.pos).le).trans_lt (h.threshold v h₁ h₂)
    unfold support at hh
    unfold drift at hh
    unfold tied ties
    linarith only [hh]
  · by_contra! hh
    have ht := htest (hat u) hv (hat_self hn) (safe_self ..)
    rw [support_self] at ht
    exact (mix_threshold_row hw hc).not_ge ((add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (mix_support hw hc hv (hat_self hn) hh) (by norm_num))).trans ht)
end Gap.Halfspace.Two.Test

namespace Gap.Halfspace.Two.Test
open Finset Real
variable {n : ℕ} {k l : Fin n → ℤ} {r s : ℝ}
theorem stable_scale {c : ℝ} (hc₁ : 1 ≤ c) (h : vec k = c • vec l)
    (hs : Stable l s) (hr : 0 ≤ r) (hle : r ≤ c * s) : Stable k r := by
  have hc : 0 < c := one_pos.trans_le hc₁
  have hm : rate (mass k) ≤ rate (mass l) := by
    apply rate_anti
    have h0 : 0 ≤ mass l := dot_self_nonneg _
    rw [show mass k = c^2*mass l by unfold mass; rw [h,dot_smul_left,dot_smul_right]; ring]
    nlinarith only [h0,mul_nonneg h0 (show 0 ≤ c^2-1 by nlinarith only [hc₁])]
  intro w ho hw hf
  have he : c • (vec l + c⁻¹ • w) = vec k + w := by
    rw [smul_add, ← h, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  have hstrict : Strict (vec l + c⁻¹ • w) := by
    intro x hx
    apply hf x
    rw [← he,lin_smul,hx,mul_zero]
  rw [← he,W_smul _ hc]
  refine (add_le_add le_rfl hm).trans_lt ?_
  apply hs _ _ _ hstrict
  · rw [h,dot_smul_left] at ho
    rw [dot_smul_right,(mul_eq_zero.mp ho).resolve_left hc.ne',mul_zero]
  · rw [dot_smul_left,dot_smul_right,← mul_assoc,← sq,inv_pow,inv_mul_eq_div,
      div_le_iff₀ (by positivity),mul_comm]
    exact hw.trans (by simpa [mul_pow] using pow_le_pow_left₀ hr hle 2)
theorem halve_contact {a b m t : ℕ} (h : Two.Matches k ⟨0,a,0,b,0,m⟩)
    (hs : ∀ l : Fin n → ℤ, Two.Matches l ⟨a,b,0,0,0,t⟩ → Stable l ((t:ℝ)/1000))
    (hle : m ≤ 2*t) : Stable k ((m:ℝ)/1000) := by
  obtain ⟨hmax,h₁,h₂,h₃,h₄,h₅⟩ := h
  let l := fun i => k i / 2
  have he (i : Fin n) : k i = 2 * l i := by
    have := hmax i
    have := absent h₁ i
    have := absent h₃ i
    have := absent h₅ i
    unfold l
    omega
  have ha (i : Fin n) : (k i).natAbs = 2 * (l i).natAbs := by
    rw [he,Int.natAbs_mul]; rfl
  have hl (i : Fin n) : (l i).natAbs ≤ 2 := by have := hmax i; rw [ha] at this; omega
  have hc (j : ℕ) : Two.multiplicity l j = Two.multiplicity k (2*j) := by
    simp only [Two.multiplicity, ha, Nat.mul_right_inj (by decide : (2:ℕ) ≠ 0)]
  have hz (j : ℕ) (hj : 2 < j) : Two.multiplicity l j = 0 := by
    apply card_eq_zero.mpr
    ext i
    simp [ne_of_lt ((hl i).trans_lt hj)]
  have hm : Two.Matches l ⟨a,b,0,0,0,t⟩ :=
    ⟨fun i => (hl i).trans (by decide), (hc 1).trans h₂, (hc 2).trans h₄,
      hz 3 (by decide), hz 4 (by decide), hz 5 (by decide)⟩
  apply stable_scale (c := 2) (by norm_num) _ (hs l hm) (by positivity)
  · have he' : (m:ℝ) ≤ 2*t := by exact_mod_cast hle
    linarith
  · funext i
    simp [vec, he i]
theorem triple_pair (h : Two.Matches k ⟨0,0,2,0,0,600⟩) : Stable k (600/1000) := by
  apply reflect_stable
  let w := fun i => (k i).natAbs
  let l := block fun i => w i / 3
  have hw : Matches w [(3,2)] := matches_row h
  have hs (i : Fin n) : w i = 0 ∨ w i = 3 := by
    by_cases hz : w i = 0
    · exact Or.inl hz
    have hm := hw.type_mem i
    simpa [types,hz] using hm
  have he : vec (block w) = (3 : ℝ) • vec l := by
    funext i
    rcases hs i with h|h <;> norm_num [l,vec,block,h]
  have hd : 0 < mass l := by
    have ha := hw.energy_eq
    rw [mass,he,dot_smul_left,dot_smul_right] at ha
    norm_num [energy,groupSum] at ha
    unfold mass
    linarith
  have hp : (∑ i, l i) % 2 = 0 := by
    have ht := hw.sum_all (fun a => ((a/3:ℕ):ℤ)) (by norm_num)
    change (∑ i, ((w i/3:ℕ):ℤ)) % 2 = 0
    rw [ht]; norm_num [groupSum]
  have hf : flat l := by
    intro i
    rcases hs i with h|h <;> norm_num [l,block,h]
  exact stable_scale (by norm_num) he (flat_stable l hd hp hf) (by norm_num) (by norm_num)
end Gap.Halfspace.Two.Test

