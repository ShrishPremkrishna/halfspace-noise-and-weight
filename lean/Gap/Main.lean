import Gap.Contacts
import Gap.SelectJoin
/-! # The gap in the 2/π theorem

For every ε > 0 there is c > 0 such that every strict homogeneous halfspace
with unit normal and an entry of size at least ε has W ≥ 2/π + c, in every
dimension. A contact k of a has mass at most 5072/ε⁴, so the rate at that
number serves for all of them. -/
open Halfspace Halfspace.Two Real
namespace Gap

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma milli_le : upperContacts.all (fun r => decide (r.milli ≤ 1000)) = true := by decide +kernel

/-- An entry of a and the mass of a contact of a. -/
lemma mass_le {n : ℕ} {a : Fin n → ℝ} {k : Fin n → ℤ} {r : ℝ} (h : Near upperContacts a k r)
    (ha : dot a a = 1) (i : Fin n) : a i^4 * mass k ≤ 5072 := by
  have hd := h.pos
  have h1 := Halfspace.Two.Test.one_le_mass hd
  have hk4 : ∀ j, (k j:ℝ)^4 ≤ ∑ j, vec k j^4 := fun j =>
    Finset.single_le_sum (f := fun j => vec k j^4) (fun j _ => by positivity) (Finset.mem_univ j)
  have hr : r ≤ 1 ∧ (k i:ℝ)^4 ≤ 625+8*mass k := by
    rcases h.listed with ⟨hf,hr⟩|⟨_,hr,hr'⟩|⟨row,hm,hk,hr⟩
    · refine ⟨by linarith,?_⟩
      have hs : |(k i:ℝ)| ≤ 1 := by exact_mod_cast hf i
      have := pow_le_pow_left₀ (abs_nonneg _) hs 4
      rw [Even.pow_abs (by decide : Even 4)] at this
      linarith
    · refine ⟨by linarith,?_⟩
      have := (div_le_iff₀ hd).mp hr
      linarith [hk4 i]
    · have hs : row.milli ≤ 1000 := of_decide_eq_true (List.all_eq_true.mp milli_le row hm)
      have hs' : (row.milli:ℝ) ≤ 1000 := by exact_mod_cast hs
      refine ⟨by linarith,?_⟩
      have h5 : |(k i:ℝ)| ≤ 5 := by
        have h6 : ((k i).natAbs:ℝ) ≤ 5 := by exact_mod_cast hk.1 i
        rwa [Nat.cast_natAbs,Int.cast_abs] at h6
      have := pow_le_pow_left₀ (abs_nonneg _) h5 4
      rw [Even.pow_abs (by decide : Even 4)] at this
      linarith
  obtain ⟨hr,hk⟩ := hr
  have hs := h.forward
  have he := (cap_iff_error ha hs).mp h.cap
  have he0 := dot_self_nonneg (error a k)
  have hsd : dot a (vec k)^2 ≤ mass k := by
    rw [error_sq ha hs,sub_nonneg,le_div_iff₀ (by positivity)] at he0
    nlinarith only [he0,hd]
  have hei : error a k i^2 ≤ 1 := by
    refine le_trans ?_ (he.trans (pow_le_one₀ h.nonneg hr))
    rw [dot_self_eq]
    exact Finset.single_le_sum (f := fun j => error a k j^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have ha' : a i * mass k = dot a (vec k) * ((k i:ℝ)+error a k i) := by
    simp only [error,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,vec]
    field_simp; ring
  have h2 : a i^2 * mass k ≤ 2*((k i:ℝ)^2+1) := by
    have e : (a i^2*mass k)*mass k = dot a (vec k)^2*((k i:ℝ)+error a k i)^2 := by
      rw [← mul_pow,← ha']; ring
    have e2 : ((k i:ℝ)+error a k i)^2 ≤ 2*((k i:ℝ)^2+1) := by
      nlinarith only [hei,sq_nonneg ((k i:ℝ)-error a k i)]
    refine le_of_mul_le_mul_right ?_ hd
    rw [e,mul_comm (2*((k i:ℝ)^2+1))]
    exact mul_le_mul hsd e2 (sq_nonneg _) hd.le
  have h3 : (a i^2*mass k)^2 ≤ 8*((k i:ℝ)^4+1) := by
    refine (pow_le_pow_left₀ (by positivity) h2 2).trans ?_
    nlinarith only [sq_nonneg ((k i:ℝ)^2-1)]
  refine le_of_mul_le_mul_right ?_ hd
  nlinarith only [h3,hk,h1]

lemma selects {n : ℕ} {a : Fin n → ℝ} (ha : dot a a = 1) (hu : ∀ i, |a i| < 0.80) :
    Gap.Halfspace.Two.Selects upperContacts a := by
  by_cases h : ∀ i, |a i| ≤ 0.20
  · exact Gap.Halfspace.Two.small_upperContacts a ha h
  push Not at h
  exact Gap.Halfspace.Two.Sel.Middle.Grid.middle _root_.Halfspace.Two.Sel.Middle.grid_checked
    Gap.Halfspace.Two.high_upperContacts Gap.Halfspace.Two.concentrated_upperContacts a ha h hu

theorem main (ε : ℝ) (hε : 0 < ε) : ∃ c : ℝ, 0 < c ∧
    ∀ (n : ℕ) (a : Fin n → ℝ), dot a a = 1 → Strict a → (∃ i, ε ≤ |a i|) → 2/π + c ≤ W a := by
  refine ⟨min (1e-10*ε^4) (rate (5072/ε^4)),lt_min (by positivity) (rate_pos _),?_⟩
  rintro n a ha hf ⟨i,hi⟩
  have hW : F a^2 ≤ W a := W_ge_abs a ((dot_self_eq a).symm.trans ha)
  have h4 : ε^4 ≤ a i^4 := by
    rw [← Even.pow_abs (by decide : Even 4) (a i)]
    exact pow_le_pow_left₀ hε.le hi 4
  have hsum : ε^4 ≤ ∑ i, a i^4 := h4.trans
    (Finset.single_le_sum (f := fun j => a j^4) (fun j _ => by positivity) (Finset.mem_univ i))
  have hκ : √(2/π)^2 = 2/π := sq_sqrt (by positivity)
  have hκ' : 1/2 ≤ √(2/π) := by
    apply le_sqrt_of_sq_le
    rw [le_div_iff₀ pi_pos]
    linarith [pi_le_four]
  have hlt : √(2/π) < 0.798 := by
    rw [sqrt_lt' (by norm_num),div_lt_iff₀ pi_pos]
    linarith [pi_gt_d4]
  -- a large first moment
  have big (h : √(2/π)+1e-10*ε^4 ≤ F a) : 2/π+min (1e-10*ε^4) (rate (5072/ε^4)) ≤ W a := by
    refine le_trans ?_ hW
    refine (add_le_add le_rfl (min_le_left _ _)).trans ?_
    have h0 : 0 < ε^4 := by positivity
    have := pow_le_pow_left₀ (by positivity) h 2
    nlinarith only [this,hκ,hκ',h0,mul_nonneg (sub_nonneg.mpr hκ') h0.le]
  by_cases hl : ∃ j, 0.80 ≤ |a j|
  · obtain ⟨j,hj⟩ := hl
    apply big
    have h1 : |a i| ≤ 1 := by
      rw [← sq_le_one_iff_abs_le_one,← ha,dot_self_eq]
      exact Finset.single_le_sum (f := fun j => a j^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have h2 : ε^4 ≤ 1 := pow_le_one₀ hε.le (hi.trans h1)
    have := hj.trans (abs_le_first a j)
    change _ ≤ F a at this
    linarith
  push Not at hl
  by_cases hF : √(2/π)+1e-10*ε^4 ≤ F a
  · exact big hF
  push Not at hF
  obtain ⟨k,r,hk⟩ := selects ha hl (hF.trans_le (by linarith))
  refine le_trans (add_le_add le_rfl ((min_le_right _ _).trans (rate_anti ?_))) (win_near hk ha hf).le
  rw [le_div_iff₀ (by positivity)]
  have := mass_le hk ha i
  nlinarith only [this,h4,hk.pos]

#print axioms main
end Gap
