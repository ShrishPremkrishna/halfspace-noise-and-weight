import Gap.Events
import Half.FullBlocks
/-! # Every listed block is stable with the rate: all lists restated -/
open Halfspace Halfspace.Two Halfspace.Two.Test
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Gap.Halfspace.Two.Test
open Finset Real
variable {n : ℕ}
noncomputable section
variable {z : ℝ} {a : Weights n} {q : Gram n}
/-- Check the integer row part of a direct certificate. The coefficient
identity and the scalar threshold remain separate hypotheses. -/
theorem stable_of_rows {k : Fin n → ℤ} {r t g h u b : ℝ}
    {f : Cube n → ℝ} {d : Fin n → ℝ} {R : Three n}
    (hd : 0 < mass k) (hp : 0 < prob k) (hr : 0 ≤ r) (ht : r ≤ t)
    (hs : √((mass k + t^2)*(2/Real.pi+rate (mass k))) < F (vec k) + t*(prob k*g))
    (hh : 0 < h) (hu : 0 < u) (hb : b ≤ 1) (hf : ∀ x, |f x| ≤ b)
    (hdr : ∀ v, dot (vec k) v = 0 → dot d v = drift k v / prob k - aux k f v)
    (hz : 0 < z) (hc : checkRows a q = true)
    (he : sym (gramReal q z) =
      sym (directTensor k g u h (coeff b h) d + shift (vec k) R)) : Stable k r := by
  apply stable hd hp hr ht hs hh hu hb hf
  intro v ho hv
  rw [← hdr v ho]
  obtain ⟨ha, hq, hn, hdiag⟩ := rows_of_check hz hc
  exact quartic_of_rows v he ha hq hn hdiag ho hv
end
end Gap.Halfspace.Two.Test

namespace Gap.Halfspace.Two
open Real Finset
noncomputable section
variable {n : ℕ} {a : Fin n → ℝ} {k : Fin n → ℤ} {r : ℝ}
lemma Near.win {rows : List ContactRow} (h : Near rows a k r) (ha : dot a a = 1) (hf : Strict a)
    (hs : Stable k r) : 2/π+rate (mass k) < W a := by
  have hp := div_pos h.pos h.forward
  have he : vec k + error a k = (mass k / dot a (vec k)) • a := by
    unfold error
    abel
  have hn : Strict (vec k + error a k) := by
    rw [he]
    intro x
    rw [lin_smul]
    exact mul_ne_zero hp.ne' (hf x)
  have hw := hs _ (error_orthogonal h.forward) ((cap_iff_error ha h.forward).mp h.cap) hn
  rwa [he, W_smul a hp] at hw
end
end Gap.Halfspace.Two

copy_theorems Halfspace.Two.Test.Full.stable_listed Halfspace.Two.Test.Full.replays Halfspace.Two.Test.listComplete
  Halfspace.Two.Test.eventRows Halfspace.Two.Table.maximum_two
  over Halfspace.Two.Stable Halfspace.Two.MixedAt Halfspace.Two.Test.mix_threshold_row
  Halfspace.Two.Test.Valid Halfspace.Two.Test.LightBounds Halfspace.Two.Test.target_upper

theorem Gap.win_near {n : ℕ} {a : Fin n → ℝ} {k : Fin n → ℤ} {r : ℝ} (h : Near upperContacts a k r)
    (ha : dot a a = 1) (hf : Strict a) : 2/Real.pi+rate (mass k) < W a :=
  Gap.Halfspace.Two.Near.win h ha hf (Gap.Halfspace.Two.Test.Full.stable_listed
    Gap.Halfspace.Two.Test.Full.replays
    (Gap.Halfspace.Two.Test.listComplete (fun hd he hr => (Gap.Halfspace.Two.Table.maximum_two hd he hr).1)
      Gap.Halfspace.Two.Test.eventRows) k r h.pos h.parity h.nonneg h.listed)

#print axioms Gap.win_near
