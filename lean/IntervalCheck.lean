import IntervalChallenge
import Near.Interval

namespace IntervalChallenge

theorem verifiedSurplus : surplus (1/51539607552) := by
  intro n a b ha hb f
  have he : f = Third.half a 0 b := by
    funext x; simp [f,Third.half,Third.cut,Third.score,Third.bit]
  rw [he, mul_comm (1/51539607552:ℝ), ← div_eq_mul_one_div]
  exact Near.surplus ha b hb

theorem verified : affine (1/10^22) := by
  intro n a s b r hb hr
  exact Near.near_affine hr a s b hb

#print axioms verifiedSurplus
#print axioms verified

end IntervalChallenge
