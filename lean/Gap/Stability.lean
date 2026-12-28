import Gap.NearZero
import RegHalf.XMain
/-! # Full stability of the 2/π theorem

With all entries at most 10⁻⁹ the regular theorem gives the fourth moment with
constant 10⁻⁷. With a larger entry the gap is a constant, and ∑ aᵢ⁴ ≤ 1. -/
open Real Finset Halfspace Halfspace.Two
namespace Gap

lemma sum_four_le {n : ℕ} {a : Fin n → ℝ} (ha : dot a a = 1) : ∑ i, a i^4 ≤ 1 := by
  rw [dot_self_eq] at ha
  rw [← ha]
  refine sum_le_sum fun i _ => ?_
  have h : a i^2 ≤ 1 := by
    rw [← ha]
    exact single_le_sum (f := fun j => a j^2) (fun j _ => sq_nonneg _) (mem_univ i)
  nlinarith only [h,sq_nonneg (a i)]

theorem stability : ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (a : Fin n → ℝ),
    dot a a = 1 → Strict a → 2/π + c*∑ i, a i^4 ≤ W a := by
  obtain ⟨c,hc,gap⟩ := main (1/10^9) (by norm_num)
  refine ⟨min c (1/10^7),lt_min hc (by norm_num),fun n a ha hf => ?_⟩
  have h0 : 0 ≤ ∑ i, a i^4 := sum_nonneg fun i _ => by positivity
  by_cases h : ∀ i, |a i| ≤ 1/10^9
  · have hr : 2/π + 1/10^7*∑ i, a i^4 ≤ W a :=
      Regular.regular_halfspaces_explicit n a ((dot_self_eq a).symm.trans ha) h hf
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right (min_le_right _ _) h0)).trans hr
  · push Not at h
    obtain ⟨i,hi⟩ := h
    refine le_trans (add_le_add le_rfl ?_) (gap n a ha hf ⟨i,hi.le⟩)
    exact (mul_le_mul (min_le_left _ _) (sum_four_le ha) h0 hc.le).trans_eq (mul_one _)

#print axioms stability
end Gap
