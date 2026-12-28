import Gap.Copy
import Half.SelGridReplay
import Half.SelSmall
import Half.TreeEnd
import Half.SelGridJoin
import Half.SelListed
/-! # Selection with room: a vector without a contact has
F(a) ≥ √(2/π) + 10⁻¹⁰ ∑ aᵢ⁴

The base theorems by hand, with the old proofs. The box check compares whole
numbers, so its strict inequality leaves 10⁻⁹. -/
open Halfspace Halfspace.Two
set_option maxRecDepth 100000

/-- Contacts are found below a slightly larger bound for F. -/
def Gap.Halfspace.Two.Selects {n : ℕ} (rows : List ContactRow) (a : Fin n → ℝ) : Prop :=
  F a < √(2 / Real.pi) + 1e-10*∑ i, a i^4 → Contact rows a

section
open Halfspace Halfspace.Two Halfspace.Two.Sel
namespace Gap.Halfspace.Two.Sel
open Real MeasureTheory Filter Finset
noncomputable section
variable {n : ℕ} {a : Fin n → ℝ} {T b D L : ℝ}
theorem select_of_excess {rows : List ContactRow} {C : ℝ} (ht : 0 < T) (hb : 0 < b)
    (hβ : ∑ i, a i^4 = b^2) (hd : 0 < D) (hc : kappa*(C+1e-9) ≤ credit a T b D L)
    (he : ¬ Contact rows a → (∫ z in excessSet a T b D L, excessAt a T b L z) ≤ kappa*C) :
    Selects rows a := by
  intro hF
  by_contra hn
  change F a < kappa + _ at hF
  rw [hβ] at hF
  have hneg : (F a-kappa)/b^2 < 1e-10 := by
    rw [div_lt_iff₀ (by positivity)]; linarith only [hF]
  linarith only [hc, he hn, excess_comparison a ht hb hd L, hneg, kappa_lower]
end
end Gap.Halfspace.Two.Sel
end

section
open Halfspace Halfspace.Two Halfspace.Two.Sel Halfspace.Two.Sel.Path
namespace Gap.Halfspace.Two.Sel.Path
open Real MeasureTheory Finset
noncomputable section
variable {ρ : Type*} {n : ℕ}
variable {s : Table ρ} {a : Fin n → ℝ} {T b D L : ℝ} {k l : Fin n → ℤ} {v : Layout ρ n}
  {z z' : ℝ}
/-- The ordered replay's unconditional implication once a box is certified. -/
theorem select_of_potential {rows : List ContactRow} (hs : Verified s)
    (ha : dot a a = 1) (h₀ : ∀ i, 0 ≤ a i) (ht : 0 < T) (hb : 0 < b) (hβ : ∑ i, a i^4 = b^2) (hd : 0 < D)
    (hb₀ : s.b₀ ≤ b) (hc : kappa*(s.budget+1e-9) ≤ credit a T b D L)
    (hv : ¬ Contact rows a → ∃ v, Fits s a T b D L v) : Selects rows a := by
  refine select_of_excess ht hb hβ hd hc fun hn => ?_
  obtain ⟨v,h⟩ := hv hn
  exact h.bound hs ha h₀ ht hb hd hb₀
end
end Gap.Halfspace.Two.Sel.Path
end

section
open Halfspace Halfspace.Two Halfspace.Two.Sel
namespace Gap.Halfspace.Two.Sel
open Real Finset
noncomputable section
variable {n : ℕ} {a : Fin n → ℝ} {rows : List ContactRow}
lemma selects_perm (σ : Equiv.Perm (Fin n)) (h : Selects rows (a ∘ σ)) : Selects rows a := by
  intro hf
  have he : F (a ∘ σ) = F a := by
    rw [F, F, ← Ex_equiv (G.shuffle σ) (fun x => |lin a x|)]
    simp only [G.shuffled_lin,Function.comp_def]
  have h4 : ∑ i, (a ∘ σ) i^4 = ∑ i, a i^4 := Equiv.sum_comp σ (fun i => a i^4)
  obtain ⟨k,r,hk⟩ := h (by rw [he,h4]; exact hf)
  have hm : mass (k ∘ σ.symm) = mass k := by
    rw [mass, mass, dot_self_eq, dot_self_eq]
    exact Equiv.sum_comp σ.symm (fun i => vec k i^2)
  have hs : dot a (vec (k ∘ σ.symm)) = dot (a ∘ σ) (vec k) := by
    rw [dot, ← Equiv.sum_comp σ (fun i => a i*vec (k ∘ σ.symm) i)]
    simp [dot,vec]
  refine ⟨k ∘ σ.symm,r,?_,?_,hk.nonneg,listed_perm hk.listed _,?_,?_⟩
  · rw [hm]; exact hk.pos
  · rw [show ∑ i, (k ∘ σ.symm) i = ∑ i, k i from Equiv.sum_comp σ.symm k]
    exact hk.parity
  · rw [hs]; exact hk.forward
  · rw [hm,hs]; exact hk.cap
open _root_.Halfspace.Two.Sel.Path
namespace Path
def Certified (rows : List ContactRow) (a : Fin n → ℝ) (b : ℝ) : Prop :=
  ∃ (ρ : Type) (s : Table ρ) (T D L : ℝ), Verified s ∧ 0 < T ∧ 0 < D ∧ s.b₀ ≤ b ∧
    kappa*(s.budget+1e-9) ≤ credit a T b D L ∧ (¬ Contact rows a → ∃ v, Fits s a T b D L v)
lemma Certified.selects {h b : ℝ} (ha : Normalized a h b) (hc : Certified rows a b) :
    Selects rows a := by
  obtain ⟨_,s,T,D,L,hs,ht,hd,hb,hc,hv⟩ := hc
  exact select_of_potential hs ha.unit ha.nonneg ht ha.positive ha.moment hd hb hc hv
end Path
end
end Gap.Halfspace.Two.Sel
end

section
open Halfspace Halfspace.Two Halfspace.Two.Sel Halfspace.Two.Sel.Middle
namespace Gap.Halfspace.Two.Sel.Middle
open Real
noncomputable section
variable {n : ℕ} {a : Fin n → ℝ} {H β : ℝ} {N h U b B C : ℕ}
theorem credit_box (ha : Path.Normalized a H β) (hN : 0 < N) (h₀ : 200 ≤ h)
    (hh : (h:ℝ)/1000 ≤ H) (hH : H ≤ (U:ℝ)/1000) (hu : U ≤ 550)
    (hb : 40 ≤ b) (hl : (b:ℝ)/1000 ≤ β) (hB : β ≤ (B:ℝ)/1000)
    (hc : C*100 < Middle.credit N h U b B) :
    kappa*((C:ℝ)/10000000+1e-9) ≤ Sel.credit a 2.8 β (1/(2*H)) 1.06 := by
  have h₁ : (200:ℝ) ≤ h := by exact_mod_cast h₀
  have h₂ : (U:ℝ) ≤ 550 := by exact_mod_cast hu
  have h₃ : 200 ≤ U := by exact_mod_cast (show (200:ℝ) ≤ U by linarith)
  have hp : 0 < origin N h b B := by unfold Middle.credit at hc; omega
  have ho := origin_credit ha hN hh (by linarith) (by linarith) hl hB hp
  have hw := weak_credit ha hH hB hb hl hu h₃
  rw [Sel.credit]
  refine le_trans ?_ (sub_le_sub ho hw)
  rw [← mul_sub]
  apply mul_le_mul_of_nonneg_left _ kappa_pos.le
  have hm : C*100 + 1 + weak U b B ≤ origin N h b B := by unfold Middle.credit at hc; omega
  have hm' : (C:ℝ)*100 + 1 + weak U b B ≤ origin N h b B := by exact_mod_cast hm
  norm_num only [Q,Nat.cast_ofNat]
  linarith only [hm']
theorem credit_mesh {d : BoxData} {step : ℕ} (ha : Path.Normalized a H β)
    (hd : validBox d = true) (hi : InBox d H β) (hN : 0 < N) (hs : 0 < step)
    (hc : allN (ceilQ (d.bhi-d.blo) step) (fun k =>
      let b := d.blo + step*k
      decide (Middle.credit N d.hlo d.hhi b (min (b+step) d.bhi) > C*100)) = true) :
    kappa*((C:ℝ)/10000000+1e-9) ≤ Sel.credit a 2.8 β (1/(2*H)) 1.06 := by
  simp only [validBox,Bool.and_eq_true,decide_eq_true_eq] at hd
  obtain ⟨k,hk,hb,hB⟩ := subintervals (step := step) (by omega : d.blo < d.bhi) hs hi.blo hi.bhi
  have hh := (allN_iff _ _).mp hc k hk
  exact credit_box ha hN (by omega) hi.hlo hi.hhi (by omega) (by omega) hb hB (of_decide_eq_true hh)
theorem budget_credit {d : BoxData} (ha : Path.Normalized a H β)
    (hd : validBox d = true) (hi : InBox d H β) (hc : budgets d C = true) :
    kappa*((C:ℝ)/10000000+1e-9) ≤ Sel.credit a 2.8 β (1/(2*H)) 1.06 :=
  credit_mesh ha hd hi (budgetN_pos d) (budgetStep_pos d) hc
end
end Gap.Halfspace.Two.Sel.Middle
end

section
open Halfspace Halfspace.Two Halfspace.Two.Sel Halfspace.Two.Sel.Middle
namespace Gap.Halfspace.Two.Sel.Middle
noncomputable section
variable {p : Param} {rows : List Row} {C : ℕ} {r : Row}
  {n : ℕ} {a : Fin n → ℝ} {k : Fin n → ℤ} {H β : ℝ} {d : BoxData}
theorem scalar_certified (ha : Path.Normalized a H β) (hi : InBox d H β) (hs : ScalarBox d) :
    Path.Certified upperContacts a β := by
  obtain ⟨hd,rows,C,hb,hc,hrows,hedges⟩ := hs
  have hu := bounds_of_valid hd hi
  have hh := ha.positive.trans_le ha.bounds.2
  exact ⟨Row,asTable (params d) rows C,2.8,1/(2*H),1.06,verified hu hrows,
    by norm_num,by positivity,hu.blo,budget_credit ha hd hi hb,
    fun hn => fits ha hu hn hc hrows hedges⟩
end
end Gap.Halfspace.Two.Sel.Middle
end

section
open Halfspace Halfspace.Two Halfspace.Two.Sel
namespace Gap.Halfspace.Two.Sel
open Real MeasureTheory Finset
noncomputable section
variable {n : ℕ}
/-- Normalized budget for the near set. The central interval ends at D,
and the positive tail may start later, at 1/(2h). -/
theorem select_of_near {rows : List ContactRow} {a : Fin n → ℝ} (ha : dot a a = 1)
    {T b D R β τ L h H B N : ℝ} (ht : 0 < T) (hb : 0 < b) (he : beta a = b^2)
    (hβ : b^2 ≤ β) (hR : 0 < R) (hD : R ≤ D) (hs : b*D/T ≤ 1/4)
    (hc : ∀ i, D*|a i| ≤ 1/2)
    (hτ : 0 < τ) (hu : τ ≤ π^2/2) (hh : 0 < h) (hB : h ≤ B)
    (hm : 2*B^2 ≤ τ) (hl : h^4 ≤ beta a)
    (h₀ : ∀ i, 0 ≤ a i) (hH : ∀ i, a i ≤ H)
    (hcut : live a T b D ⊆ Set.Ioi (1/(2*h)))
    (hnear : ¬ Contact rows a → (∫ z in nearSet a T b D L, tailAt a T b z) ≤ kappa*N)
    (hcost : kappa*N + weakCost (1/4) H B τ L + truncation β R + kappa/(3*T^2) + 1e-10 ≤
      kappa*fullGain (b^2)) :
    Selects rows a := by
  intro hF
  by_contra hn
  have hne := hnear hn
  have ht' := tail_split ha ht hb he (hR.trans_le hD) hτ hu hh hB hm hl h₀ hH hcut (L := L)
  have hg := integrated_gain ha ht hb he hβ hR hD hs hc
  change F a < kappa + _ at hF
  rw [show ∑ i, a i^4 = b^2 from he] at hF
  have hneg : (F a-kappa)/b^2 < 1e-10 := by
    rw [div_lt_iff₀ (by positivity)]; linarith only [hF]
  linarith only [hne, ht', hg, hneg, hcost]
end
end Gap.Halfspace.Two.Sel
end

section
open Halfspace Halfspace.Two Halfspace.Two.Sel
namespace Gap.Halfspace.Two.Sel
open Real MeasureTheory Finset
noncomputable section
theorem small_cost {b : ℝ} (hb : b^2 ≤ 0.04) :
    kappa*0.037 + weakCost (1/4) 0.20 0.20 0.7 1.245 + truncation 0.04 2.5 +
      kappa/(3*2.75^2) + 1e-10 ≤ kappa*fullGain (b^2) := by
  have h := mul_le_mul_of_nonneg_left (fullGain_lower (sq_nonneg b) (by linarith)) kappa_pos.le
  rw [show kappa/(3*2.75^2) = kappa*(16/363) by ring]
  linarith only [h, kappa_lower, small_weak, small_truncation]
end
end Gap.Halfspace.Two.Sel
end

section
open Halfspace Halfspace.Two Halfspace.Two.Trees
namespace Gap.Halfspace.Two.Trees
open Real Finset
open Halfspace.G (entry)
noncomputable section
end
end Gap.Halfspace.Two.Trees
namespace Gap.Halfspace.Two.Trees
open Real Finset
open Halfspace.G (entry)
noncomputable section
variable {n : ℕ} {a : Fin n → ℝ} {o j t : ℕ}
/-- A putative counterexample in the concentrated region, after sorting. -/
structure Bad (a : Fin n → ℝ) : Prop where
  sorted : Antitone a
  nonneg : ∀ i, 0 ≤ a i
  unit : dot a a = 1
  small : F a < √(2 / π) + 1e-10*∑ i, a i^4
  missed : ¬ Contact upperContacts a
variable {xs : Box}
end
end Gap.Halfspace.Two.Trees
end

section
open Halfspace Halfspace.Two Halfspace.Two.Trees
namespace Gap.Halfspace.Two.Trees
open Real Finset
noncomputable section
variable {mesh : ℕ}
end
end Gap.Halfspace.Two.Trees
namespace Gap.Halfspace.Two.Trees
open Real Finset
noncomputable section
variable {n : ℕ} {a : Fin n → ℝ} {row : Row}
end
lemma passes_sound {n : ℕ} {a : Fin n → ℝ} {row : Row} (h : MeshOK row) {f : ℕ → ℕ}
    (hf : ∀ jw ∈ row, (f jw.1 : ℝ) ≤ P * (1 - prodAt a jw.1))
    (hp : passes row f = true) : √(2 / π) + 1e-10 < F a := by
  have hk : √(2 / π) + 1e-10 < (0.797885 : ℝ) := by
    rw [← lt_sub_iff_add_lt,Real.sqrt_lt' (by norm_num), div_lt_iff₀ pi_pos]
    linarith [Real.pi_gt_d20]
  apply hk.trans_le
  have ht : (797887000 : ℝ) * P ≤ accum f row := by
    exact_mod_cast of_decide_eq_true hp
  have he := ht.trans ((lin_bound hf).trans (mul_le_mul_of_nonneg_left (weighted_mean h a) Ppos.le))
  norm_num [B,P,allowance] at he
  unfold F
  linarith only [he]
end Gap.Halfspace.Two.Trees
end

copy_theorems Halfspace.Two.Trees.Valid Halfspace.Two.Trees.Safe Halfspace.Two.Trees.Valid.mesh Halfspace.Two.Trees.Valid.bound
  Halfspace.Two.Trees.Valid.contact Halfspace.Two.Trees.reject_safe Halfspace.Two.Trees.join_safe
  over Halfspace.Two.Selects Halfspace.Two.Trees.Bad Halfspace.Two.Sel.Path.Certified Halfspace.Two.Trees.passes_sound Halfspace.Two.Sel.Middle.budget_credit

section
open Halfspace Halfspace.Two Halfspace.Two.Trees
namespace Gap.Halfspace.Two.Trees
open Real Finset
variable {cut : Bool} {xs : Box} {t c fuel : ℕ} {r : Rule}
theorem verify_safe (hr : Valid r) (h : verifyWith cut r fuel xs t c = true) : Safe xs t cut := by
  induction fuel generalizing xs t c with
  | zero => simp [verifyWith] at h
  | succ fuel ih =>
    rw [verifyWith] at h
    split_ifs at h
    · exact reject_safe h
    · exact hr.contact h t cut
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      intro a ha _ hn hs
      have he := passes_sound (hr.mesh _) (fun jw _ =>
        hr.bound ha hs hn h.1.1 h.1.2 _ jw.1) h.2
      have h4 : ∑ i, a i^4 ≤ 1 := by
        have hu := ha.unit
        rw [dot_self_eq] at hu
        rw [← hu]
        refine Finset.sum_le_sum fun i _ => ?_
        have h2 : a i^2 ≤ 1 := by
          rw [← hu]
          exact Finset.single_le_sum (f := fun j => a j^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
        nlinarith only [h2,sq_nonneg (a i)]
      exact ha.small.not_ge (by linarith only [he,h4])
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      exact join_safe _ _ h.1.1 (ih h.1.2) (ih h.2)
end Gap.Halfspace.Two.Trees
end
