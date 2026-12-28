import Gap.Stable
import Half.EventRows
/-! # The 29 event rows with the rate. Their check already uses 0.63662 for 2/π. -/
open Halfspace Halfspace.Two Halfspace.Two.Event Halfspace.Two.Event.Plan
copy_theorems Halfspace.Two.Test.RowStable over Halfspace.Two.Stable Halfspace.Two.MixedAt
namespace Gap.Halfspace.Two.Event.Plan
open Real Finset G
lemma checked {p : Plan} {i j k : ℕ} (hp : p.check i j k = true) (c : ℝ) {L : ℝ} (hL : L ≤ 0.63662) :
    √(((i:ℝ)+4*j+9*k+(p.t:ℝ)^2)*L) <
      Ex fun x : Cube i => Ex fun y : Cube j => Ex fun z : Cube k =>
        (p.price i j k (level x) (level y) (level z)).atReal c := by
  obtain ⟨ha,hb,hc⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp hp).2
  let l := p.result i j k
  have hA : 0 < (l.A:ℝ) := by exact_mod_cast ha
  have hB : |(l.B:ℝ)| ≤ (l.C:ℝ) := by exact_mod_cast hb
  have hC : 63662*((i:ℝ)+4*j+9*k+(p.t:ℝ)^2) < 100000*(l.A:ℝ)^2 := by exact_mod_cast hc
  have hπ : L ≤ 63662/100000 := hL.trans (by norm_num)
  have hs : √(((i:ℝ)+4*j+9*k+(p.t:ℝ)^2)*L) < (l.A:ℝ) := by
    apply (Real.sqrt_lt' hA).mpr
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hπ (by positivity)) (by linarith only [hC])
  have hl : (l.A:ℝ) ≤ l.atReal c := by
    have h := mul_le_mul_of_nonneg_right hB (abs_nonneg c)
    rw [← abs_mul] at h
    unfold Line.atReal
    linarith only [h,neg_le_abs ((l.B:ℝ)*c)]
  apply hs.trans_le
  unfold l result at hl
  simp only [integrate_real] at hl
  exact hl
end Gap.Halfspace.Two.Event.Plan

namespace Gap.Halfspace.Two.Event.Plan
open Real Finset G Y.Matching
noncomputable section
variable {i j k q : ℕ} {p : Plan} {V : Vec i j k q}
theorem stable_ordered (hp : p.check i j k = true) (hw : dot V V ≤ 0.7^2)
    {L : ℝ} (hL : L ≤ 0.63662) (hf : Strict (H i j k q+V)) : L < W (H i j k q+V) := by
  have hv := (Bool.and_eq_true_iff.mp hp).1
  obtain ⟨s⟩ := decompose hv hw hf
  have hb := test_le (H i j k q+V) (H i j k q+(p.t:ℝ) • direction s)
  rw [direction_norm, average (i := i) (j := j) (k := k) (q := q)] at hb
  have h := (checked hp s.c hL).trans_le ((Ex_mono fun x => Ex_mono fun y =>
    Ex_mono fun z => lower hv s x y z).trans hb)
  by_contra! hh
  exact h.not_ge (sqrt_le_sqrt (mul_le_mul_of_nonneg_left hh (by positivity)))
end
end Gap.Halfspace.Two.Event.Plan

namespace Gap.Halfspace.Two.Event
open Real Finset G
variable {i j k n q : ℕ}
theorem row {p : Plan} (hp : p.check i j k = true) :
    Test.RowStable ⟨i,j,k,0,0,700⟩ := by
  intro n K hk
  obtain ⟨q,e,he⟩ := reorder hk
  apply Test.reflect_stable
  intro v _ hv hf
  have h : dot (v ∘ e) (v ∘ e) ≤ 0.7^2 := by
    rw [show dot (v ∘ e) (v ∘ e) = dot v v from Equiv.sum_comp e (fun l => v l * v l)]
    norm_num at hv ⊢
    exact hv
  obtain ⟨hW,hs⟩ := transport e (vec (Test.block fun l => (K l).natAbs) + v)
  have hf' := hs hf
  have hsum : (vec (Test.block fun l => (K l).natAbs) + v) ∘ e =
      Plan.H i j k q + v ∘ e := by rw [← he]; rfl
  rw [hsum] at hf' hW
  rw [← hW]
  exact Plan.stable_ordered hp h (level_lt _).le hf'
end Gap.Halfspace.Two.Event

