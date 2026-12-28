import Gap.Select
import Half.FullBlocks
import Half.SelA
import Half.Join
import Half.TreeEnd
import Half.SelGridReplay
/-! # The last steps of the selection by hand, then the rest of its files -/
open Halfspace Halfspace.Two
set_option maxHeartbeats 0
set_option maxRecDepth 100000

section
open Halfspace Halfspace.Two Halfspace.Two.Sel
namespace Gap.Halfspace.Two.Sel
open Real MeasureTheory Finset
noncomputable section
variable {n : ℕ} {a : Fin n → ℝ}
theorem small_nonneg {rows : List ContactRow} (hn : SmallNear rows)
    (ha : dot a a = 1) (h₀ : ∀ i, 0 ≤ a i) (hu : ∀ i, a i ≤ 0.20) : Selects rows a := by
  obtain ⟨i,hi,hm,hl,hb⟩ := max_moments ha h₀
  let b := √(beta a)
  have hβ : 0 < beta a := (pow_pos hi 4).trans_le hl
  have hp : 0 < b := sqrt_pos.mpr hβ
  have he : beta a = b^2 := (sq_sqrt hβ.le).symm
  have hbi : b ≤ a i := le_of_sq_le_sq (by rw [← he]; exact hb) hi.le
  have hsmall : b^2 ≤ 0.04 := by nlinarith [hu i]
  have hd : 2.5 ≤ 1/(2*a i) := (le_div_iff₀ (by positivity)).mpr (by linarith [hu i])
  refine select_of_near ha (T := 2.75) (L := 1.245) (τ := 0.7)
    (by norm_num) hp he hsmall (by norm_num) hd ?_ ?_ (by norm_num) ?_ hi (hu i)
    (by norm_num) hl h₀ hu (fun _ hz => hz.1.1)
    (hn a b i ha h₀ hm (hu i) hp he) (small_cost hsmall)
  · field_simp
    linarith
  · intro j
    rw [abs_of_nonneg (h₀ j)]
    field_simp
    linarith [hm j]
  · nlinarith [pi_gt_d2]
end
end Gap.Halfspace.Two.Sel
end

section
open Halfspace Halfspace.Two Halfspace.Two.Sel
namespace Gap.Halfspace.Two.Sel
open Real Finset
noncomputable section
variable {n : ℕ} {rows : List ContactRow} {a : Fin n → ℝ}
lemma selects_signs (h : Selects rows (fun i => |a i|)) : Selects rows a := by
  intro hf
  exact contact_signs (h (by
    have h4 : ∑ i, |a i|^4 = ∑ i, a i^4 := sum_congr rfl fun i _ => Even.pow_abs (by decide) _
    rw [moment_abs,h4]; exact hf))
end
end Gap.Halfspace.Two.Sel
end

copy_theorems Halfspace.Two.Sel.Path.middle_of_sorted Halfspace.Two.Trees.Bad.root over Halfspace.Two.Selects Halfspace.Two.Trees.Bad Halfspace.Two.Sel.Path.Certified Halfspace.Two.Trees.passes_sound Halfspace.Two.Sel.Middle.budget_credit

section
open Halfspace Halfspace.Two Halfspace.Two.Sel
namespace Gap.Halfspace.Two.Sel
open Real Finset
noncomputable section
variable {n : ℕ} {a : Fin n → ℝ} {rows : List ContactRow}
open _root_.Halfspace.Two.Sel.Path
namespace Path
/-- Split at a moment threshold. The overlap at B may be assigned to
either argument by weakening its hypotheses. -/
theorem middle_of_potentials {H L B : ℝ}
    (boxes : ∀ {m : ℕ} (v : Fin m → ℝ) (h b : ℝ), Normalized v h b → H < h → h < L →
      b ≤ B → ¬ Contact rows v → Certified rows v b)
    (tree : ∀ {m : ℕ} (v : Fin m → ℝ) (h b : ℝ), Normalized v h b → H < h → h < L →
      B < b → Selects rows v) : Middle rows H L := by
  refine middle_of_sorted fun v h b hv hlo hhi => ?_
  rcases le_or_gt b B with hb|hb
  · intro hf
    by_contra hn
    exact hn (Gap.Halfspace.Two.Sel.Path.Certified.selects hv (boxes v h b hv hlo hhi hb hn) hf)
  exact tree v h b hv hlo hhi hb
end Path
end
end Gap.Halfspace.Two.Sel
end

section
open Halfspace Halfspace.Two Halfspace.Two.Trees
namespace Gap.Halfspace.Two.Trees
open Finset Real
open Halfspace.G (entry shuffle shuffled_lin)
noncomputable section
variable {n : ℕ} {a : Fin n → ℝ} {rows : List ContactRow}
lemma selects_of_root {x : ℕ} {cut : Bool} (h : Safe [(x,80000)] 80000 cut)
    (ha : dot a a = 1) (hb : cut = true → (0.33 : ℝ)^2 ≤ ∑ i, a i^4)
    (hh : ∃ i, coord x ≤ |a i|) (hu : ∀ i, |a i| ≤ 0.80) :
    Selects upperContacts a := by
  apply Sel.selects_signs
  intro hf
  let v := fun i => |a i|
  let σ := Tuple.sortDesc v
  let b := fun i => v (σ i)
  have he : dot b b = dot a a := by
    rw [dot_self_eq,dot_self_eq,show (∑ i, b i ^ 2) = ∑ i, v i ^ 2 from
      Equiv.sum_comp σ (fun i => v i ^ 2)]
    simp [v]
  have he' : (∑ i, b i ^ 4) = ∑ i, a i ^ 4 := by
    rw [show (∑ i, b i ^ 4) = ∑ i, v i ^ 4 from Equiv.sum_comp σ (fun i => v i ^ 4)]
    simp only [v,Even.pow_abs (by decide : Even 4)]
  by_contra hc
  have hm : ¬ Contact upperContacts b := by
    intro ht
    exact hc (by simpa [b,v] using permute_contact σ.symm ht)
  have bad : Bad b := ⟨Tuple.antitone_sortDesc v,fun i => abs_nonneg _,he.trans ha,
    (by rw [show F b = F v from permute_moment σ,show ∑ i, b i^4 = ∑ i, v i^4 from
      Equiv.sum_comp σ (fun i => v i ^ 4)]; exact hf),hm⟩
  obtain ⟨i,hi⟩ := hh
  exact bad.root (fun j => hu (σ j)) (fun hg => (hb hg).trans_eq he'.symm)
    ⟨σ.symm i,by simpa [b,v] using hi⟩ h
end
end Gap.Halfspace.Two.Trees
end

copy_theorems Halfspace.Two.high_upperContacts Halfspace.Two.concentrated_upperContacts
  Halfspace.Two.small_upperContacts Halfspace.Two.Sel.Middle.Grid.middle
  over Halfspace.Two.Selects Halfspace.Two.Trees.Bad Halfspace.Two.Sel.Path.Certified Halfspace.Two.Trees.passes_sound Halfspace.Two.Sel.Middle.budget_credit
#print axioms Gap.Halfspace.Two.concentrated_upperContacts
#print axioms Gap.Halfspace.Two.Sel.Middle.Grid.middle
