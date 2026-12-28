import Near.Collision

/-! A truncated absolute moment with no sorting or orientation hypotheses. -/
noncomputable section
namespace Near
open Third Finset
variable {n : ℕ}

def truncAbs (d u : ℝ) : ℝ := if |u| ≤ d then |u| else 0

lemma trunc_nn (d u : ℝ) : 0 ≤ truncAbs d u := by
  unfold truncAbs; split; exact abs_nonneg _; exact le_rfl

lemma opposite_signs {d : ℝ} (u v : ℝ) :
    d/16 * band d u * close d v ≤ truncAbs d (u+v) + truncAbs d (-u+v) := by
  have hs := trunc_nn d (u+v)
  have ht := trunc_nn d (-u+v)
  unfold band close
  split
  · rename_i h
    split
    · rename_i g
      rw [mul_one, mul_one]
      have hv := abs_le.mp g
      have h₁ : d/16 ≤ |u+v| := by
        have e := abs_add_le (u+v) (-v)
        rw [add_neg_cancel_right, abs_neg] at e
        linarith [h.1]
      have h₂ : d/16 ≤ |-u+v| := by
        have e := abs_add_le (-u+v) (-v)
        rw [add_neg_cancel_right, abs_neg, abs_neg] at e
        linarith [h.1]
      by_cases e : |u+v| ≤ d
      · rw [truncAbs, ite_eq_left e]; linarith
      · have eu := abs_le.mp h.2
        have e' : |-u+v| ≤ d := by
          rw [abs_le] at e ⊢
          push Not at e
          rcases lt_or_ge (u+v) (-d) with h'|h'
          · constructor <;> linarith
          · have := e h'; constructor <;> linarith
        rw [show truncAbs d (-u+v) = |-u+v| by simp [truncAbs,e']]
        linarith
    · rw [mul_zero]; exact add_nonneg hs ht
  · rw [mul_zero, zero_mul]; exact add_nonneg hs ht

def tailSet (i : Fin n) := univ.erase i
def smaller (a : Fin n → ℝ) (i : Fin n) := (tailSet i).filter fun j => |a j| ≤ |a i|
def good (a : Fin n → ℝ) (i : Fin n) : Prop := a i ^ 2 / 4 ≤ mass a (smaller a i)
def moment (a : Fin n → ℝ) (i : Fin n) :=
  avg P (fun x => truncAbs |a i| (R a (tailSet i) x))

lemma coord_sq {a : Fin n → ℝ} (ha : mass a univ = 1) (i : Fin n) : a i ^ 2 ≤ 1 := by
  simpa [mass] using mass_le ha {i}

lemma coord_abs {a : Fin n → ℝ} (ha : mass a univ = 1) (i : Fin n) : |a i| ≤ 1 := by
  nlinarith [sq_abs (a i), coord_sq ha i]

theorem moment_lb {a : Fin n → ℝ} (ha : mass a univ = 1) (i : Fin n) (hi : good a i) :
    a i ^ 2 / 16384 ≤ moment a i := by
  rcases (abs_nonneg (a i)).eq_or_lt with h|h
  · have hz := abs_eq_zero.mp h.symm
    rw [hz]; norm_num
    exact avnn Pnn fun _ => trunc_nn _ _
  have hs : |a i|^2 / 4 ≤ mass a (smaller a i) := by rw [sq_abs]; exact hi
  obtain ⟨s,hsub,hb⟩ := choose_block h a (smaller a i) hs (fun j hj => (mem_filter.mp hj).2)
  let t := tailSet i \ s
  have hst : Disjoint s t := disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx
  have he : s ∪ t = tailSet i := union_sdiff_of_subset
    (hsub.trans (filter_subset _ _))
  have hc := collision h (coord_abs ha i) a ha t
  have h₀ := avg_mono Pnn fun x => avg_mono Pnn fun y =>
    opposite_signs (d := |a i|) (R a s x) (R a t y)
  have hf :
      avg P (fun x => avg P (fun y => truncAbs |a i| (-R a s x + R a t y))) =
      avg P (fun x => avg P (fun y => truncAbs |a i| (R a s x + R a t y))) :=
    R_flip a s (fun u => avg P (fun y => truncAbs |a i| (u + R a t y)))
  simp only [avg_add, scale, scale', hf, ← R_split a hst (truncAbs |a i|), he] at h₀
  have hr := mul_le_mul (mul_le_mul_of_nonneg_left hb (show 0 ≤ |a i|/16 by positivity))
    hc (by positivity) (mul_nonneg (by positivity) (le_trans (by norm_num : (0:ℝ) ≤ 1/8) hb))
  unfold moment
  rw [← sq_abs]
  linarith only [h₀,hr,sq_nonneg |a i|]

end Near
