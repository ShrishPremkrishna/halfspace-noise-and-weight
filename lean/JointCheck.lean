import JointStatement
import Gap.Final
import IntervalControls
import Every.Mass

/-! Check the principal results against the stand-alone statements. -/
namespace Joint
open Real

theorem verifiedGap : gap (2/π) := HalfspaceGap.gap
theorem verifiedFourthGain : fourthGain (2/π) := HalfspaceGap.stability
theorem verifiedNearZero : nearZero (2/π) := HalfspaceGap.near_zero
theorem verifiedNearHalf : nearHalf (1/10^22) := IntervalChallenge.verified
theorem verifiedCenterGain : centerGain (1/51539607552) := by
  intro n a b ha hb
  change 1/3 + 1/51539607552 * (∑ i, a i^4) ≤ ThirdChallenge.stability (Third.half a 0 b)
  rw [mul_comm (1/51539607552:ℝ), ← div_eq_mul_one_div]
  exact Near.surplus ha b hb

theorem verifiedStrictGain : strictGain (1/10^22) := by
  intro n a r ha hs hr
  exact Near.near_unit hr ha hs

theorem verifiedRemaining : remaining (1/10^22) := by
  intro r₁ r₀ d low high small n a s b r hb ha hr hr' h
  obtain ⟨hl,hu,hd⟩ := HalfspaceGap.remaining (r₁ := r₁) (r₀ := r₀) (δ := d)
    (fun t ht ht' m v u c hc hv => low t ht ht' m v u c hc hv trivial)
    (fun t ht ht' m v u c hc hv => high t ht ht' m v u c hc hv trivial)
    small hr hr' a s b hb ha h
  exact ⟨hl,hu,lt_of_not_ge (fun e => h.not_gt (verifiedNearHalf n a s b r hb e)),hd⟩

theorem verifiedEndpoint : ¬ nearHalf (1/2) := IntervalChallenge.endpoint
theorem verifiedParity : ¬ allSigns (1/10^22) := IntervalChallenge.parity

theorem verifiedMass : allCorrelations (2/π) := by
  rintro n a ⟨ha,hm⟩ r hr hr'
  exact Regular.Noise.Every.mass a ha hm hr hr'

theorem verifiedInterior : interior (2/π) := by
  rintro n a ⟨ha,hm⟩ r hr hr'
  exact Regular.Noise.Every.mass_strict a ha hm hr hr'

theorem verifiedLift : liftedDominant (2/π) := by
  rintro n f a ⟨ha,hm⟩ he
  have h : Regular.Noise.lift f = Regular.Noise.Every.vote a := funext he
  constructor
  · intro r hr hr'
    exact Regular.Noise.Every.mass_lift f a h ha hm hr hr'
  · intro r hr hr'
    have hu := Regular.Noise.stab_lift_le hr.le hr'.le f
    rw [h] at hu
    exact (Regular.Noise.Every.mass_strict a ha hm hr hr').trans_le hu

#print axioms verifiedMass
#print axioms verifiedInterior
#print axioms verifiedLift
#print axioms verifiedStrictGain
#print axioms verifiedRemaining
#print axioms verifiedEndpoint
#print axioms verifiedParity
#print axioms verifiedGap
#print axioms verifiedFourthGain
#print axioms verifiedNearZero
#print axioms verifiedNearHalf
#print axioms verifiedCenterGain

end Joint
