import Gap.Stability
/-! # The three theorems over Mathlib definitions

See JointStatement.lean for the independent statements. -/
namespace HalfspaceGap
open Finset
open scoped Real

/-- The sign with value 1 for `true` and -1 for `false`. -/
def sg (b : Bool) : ℝ := if b then 1 else -1

/-- The linear form with normal a at a point of the cube. -/
def lin {n : ℕ} (a : Fin n → ℝ) (x : Fin n → Bool) : ℝ := ∑ i, a i * sg (x i)

/-- The mean over the cube. -/
noncomputable def mean {n : ℕ} (f : (Fin n → Bool) → ℝ) : ℝ := (∑ x, f x) / 2 ^ n

/-- The Fourier coefficient of f at the set A. -/
noncomputable def coeff {n : ℕ} (f : (Fin n → Bool) → ℝ) (A : Finset (Fin n)) : ℝ :=
  mean fun x => f x * ∏ i ∈ A, sg (x i)

/-- The Fourier weight of sign(a·x) on degree one. -/
noncomputable def weight {n : ℕ} (a : Fin n → ℝ) : ℝ :=
  ∑ i, (mean fun x => Real.sign (lin a x) * sg (x i)) ^ 2

/-- The noise stability of f at correlation r. -/
noncomputable def stab {n : ℕ} (r : ℝ) (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ A : Finset (Fin n), r ^ A.card * coeff f A ^ 2

/-- The halfspace with normal a, threshold s and the value b on ties. -/
noncomputable def halfspace {n : ℕ} (a : Fin n → ℝ) (s b : ℝ) (x : Fin n → Bool) : ℝ :=
  if lin a x = s then b else Real.sign (lin a x - s)

/-- A large entry leaves a gap above 2/π, the same in every dimension. -/
theorem gap (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (a : Fin n → ℝ), ∑ i, a i ^ 2 = 1 → (∀ x, lin a x ≠ 0) →
      (∃ i, ε ≤ |a i|) → 2 / π + c ≤ weight a := by
  obtain ⟨c,hc,h⟩ := Gap.main ε hε
  exact ⟨c,hc,fun n a ha => h n a ((Halfspace.dot_self_eq a).trans ha)⟩

/-- The excess over 2/π is at least a fixed multiple of the fourth moment. -/
theorem stability :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (a : Fin n → ℝ), ∑ i, a i ^ 2 = 1 → (∀ x, lin a x ≠ 0) →
      2 / π + c * ∑ i, a i ^ 4 ≤ weight a := by
  obtain ⟨c,hc,h⟩ := Gap.stability
  exact ⟨c,hc,fun n a ha => h n a ((Halfspace.dot_self_eq a).trans ha)⟩

/-- For small correlations every halfspace is more stable than the Gaussian value. -/
theorem near_zero :
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ r : ℝ, 0 < r → r ≤ r₁ →
      ∀ (n : ℕ) (a : Fin n → ℝ) (s b : ℝ), b = 1 ∨ b = -1 → ∑ i, a i ^ 2 = 1 →
        2 / π * Real.arcsin r < stab r (halfspace a s b) := Gap.near_zero

#print axioms gap
#print axioms stability
#print axioms near_zero
end HalfspaceGap

/-! ## Witnesses used in the text

The existential statements above stay independent of the formulas for
the witnesses. Here the same arguments name the witnesses explicitly. -/

open Halfspace Halfspace.Two Real Finset
namespace Gap

theorem room_value {A B : ℝ} (hA : 0 < A) (h : √(A*(2/π)) < B) :
    0 < (B^2-A*(2/π))/(2*A) ∧
    √(A*(2/π+(B^2-A*(2/π))/(2*A))) < B := by
  have hB : 0 < B := (sqrt_nonneg _).trans_lt h
  have h' := (sqrt_lt' hB).mp h
  refine ⟨div_pos (by linarith) (by positivity), (sqrt_lt' hB).mpr ?_⟩
  have e : A*(2/π+(B^2-A*(2/π))/(2*A)) = (A*(2/π)+B^2)/2 := by field_simp; ring
  rw [e]; linarith

noncomputable def gapValue (ε : ℝ) : ℝ :=
  min (1e-10*ε^4) (rate (5072/ε^4))

theorem gap_value (ε : ℝ) (hε : 0 < ε) : 0 < gapValue ε ∧
    ∀ (n : ℕ) (a : Fin n → ℝ), dot a a = 1 → Strict a →
    (∃ i, ε ≤ |a i|) → 2/π + gapValue ε ≤ W a := by
  unfold gapValue
  refine ⟨lt_min (by positivity) (rate_pos _),?_⟩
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

theorem stability_value :
    0 < min (gapValue (1/10^9)) (1/10^7) ∧
    ∀ (n : ℕ) (a : Fin n → ℝ), dot a a = 1 → Strict a →
      2/π + min (gapValue (1/10^9)) (1/10^7)*∑ i, a i^4 ≤ W a := by
  obtain ⟨hc,gap⟩ := gap_value (1/10^9) (by norm_num)
  refine ⟨lt_min hc (by norm_num),fun n a ha hf => ?_⟩
  have h0 : 0 ≤ ∑ i, a i^4 := sum_nonneg fun i _ => by positivity
  by_cases h : ∀ i, |a i| ≤ 1/10^9
  · have hr : 2/π + 1/10^7*∑ i, a i^4 ≤ W a :=
      Regular.regular_halfspaces_explicit n a ((dot_self_eq a).symm.trans ha) h hf
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right (min_le_right _ _) h0)).trans hr
  · push Not at h
    obtain ⟨i,hi⟩ := h
    refine le_trans (add_le_add le_rfl ?_) (gap n a ha hf ⟨i,hi.le⟩)
    exact (mul_le_mul (min_le_left _ _) (sum_four_le ha) h0 hc.le).trans_eq (mul_one _)

theorem interval_value {δ c : ℝ} (hδ : 0 < δ)
    (small : ∀ r : ℝ, 0 < r → r ≤ 1/2 → Regular.Noise.Wins δ r)
    (hc : 0 < c)
    (gap : ∀ (n : ℕ) (a : Fin n → ℝ), dot a a = 1 → Strict a →
      (∃ i, δ/√(1+δ^2) ≤ |a i|) → 2/π + c ≤ W a) :
    0 < min (1/2) √(c/2) ∧ ∀ r : ℝ, 0 < r → r ≤ min (1/2) √(c/2) →
      ∀ (n : ℕ) (a : Fin n → ℝ) (s b : ℝ), b = 1 ∨ b = -1 → ∑ i, a i^2 = 1 →
      2 / π * arcsin r < Regular.Noise.stab r (Regular.Noise.threshold a s b) := by
  refine ⟨lt_min (by norm_num) (by positivity),?_⟩
  intro r hr hr' n a s b hb ha
  have hr2 : r ≤ 1/2 := hr'.trans (min_le_left _ _)
  by_cases hm : ∀ i, |a i| ≤ δ
  · exact small r hr hr2 n a s b hb ha hm
  push Not at hm
  obtain ⟨i,hi⟩ := hm
  obtain ⟨s',-,hne,hf⟩ := Regular.Noise.threshold_shift a s b hb one_pos
  rw [hf]
  have h1 := lift_ge hδ gap a s' ha ⟨i,hi.le⟩ hne
  have h2 := stab_ge hr.le (Fin.cons (-s') a : Fin (n+1) → ℝ)
  have h3 : Regular.Noise.stab r (fun x => Real.sign (Regular.lin (Fin.cons (-s') a : Fin (n+1) → ℝ) x)) ≤
      Regular.Noise.stab r (fun x => Real.sign (Regular.lin a x - s')) := by
    rw [← Regular.Noise.lift_sign]
    exact Regular.Noise.stab_lift_le hr.le (by linarith) _
  refine lt_of_lt_of_le ?_ (h2.trans h3)
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left h1 hr.le)
  refine (mul_le_mul_of_nonneg_left (arcsin_le hr hr2) (by positivity)).trans_lt ?_
  have h4 : r^2 ≤ c/2 := by
    have := pow_le_pow_left₀ hr.le (hr'.trans (min_le_right _ _)) 2
    rwa [sq_sqrt (by positivity)] at this
  have h5 : 2/π ≤ 1 := (div_le_one pi_pos).mpr (by linarith [pi_gt_three])
  have h6 : 2/π*r^2 < c := by
    nlinarith only [h4,h5,hc,mul_nonneg (sub_nonneg.mpr h5) (sq_nonneg r)]
  nlinarith only [mul_lt_mul_of_pos_left h6 hr]

#print axioms room_value
#print axioms gap_value
#print axioms stability_value
#print axioms interval_value
end Gap

namespace HalfspaceGap
open Finset Real

/-- Combine the two endpoint estimates and the small-entry estimate.
The upper endpoint and the small-entry estimate are hypotheses from the
first noise paper, so the full near-one development need not be imported. -/
theorem remaining {r₁ r₀ δ : ℝ}
    (low : ∀ r : ℝ, 0 < r → r ≤ r₁ →
      ∀ (n : ℕ) (a : Fin n → ℝ) (s b : ℝ), b = 1 ∨ b = -1 → ∑ i, a i^2 = 1 →
        2 / π * arcsin r < stab r (halfspace a s b))
    (high : ∀ r : ℝ, r₀ ≤ r → r < 1 →
      ∀ (n : ℕ) (a : Fin n → ℝ) (s b : ℝ), b = 1 ∨ b = -1 → ∑ i, a i^2 = 1 →
        2 / π * arcsin r < stab r (halfspace a s b))
    (small : ∀ r : ℝ, 0 < r → r < 1 →
      ∀ (n : ℕ) (a : Fin n → ℝ) (s b : ℝ), b = 1 ∨ b = -1 → ∑ i, a i^2 = 1 →
        (∀ i, |a i| ≤ δ) → 2 / π * arcsin r < stab r (halfspace a s b))
    {n : ℕ} {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (a : Fin n → ℝ) (s b : ℝ) (hb : b = 1 ∨ b = -1) (ha : ∑ i, a i^2 = 1)
    (h : stab r (halfspace a s b) ≤ 2 / π * arcsin r) :
    r₁ < r ∧ r < r₀ ∧ ∃ i, δ < |a i| := by
  refine ⟨lt_of_not_ge (fun e => h.not_gt (low r hr e n a s b hb ha)),
    lt_of_not_ge (fun e => h.not_gt (high r e hr' n a s b hb ha)), ?_⟩
  by_contra! hnone
  exact h.not_gt (small r hr hr' n a s b hb ha hnone)

#print axioms remaining
end HalfspaceGap

section
open Halfspace Halfspace.Two Halfspace.Two.Sel
namespace Gap

lemma origin_room :
    0.037*kappa + 0.00169 + 0.000001 + kappa/(3*2.75^2) + 1e-10 ≤ kappa/12 := by
  rw [show kappa/(3*2.75^2) = kappa*(16/363) by ring]
  linarith only [kappa_lower]

lemma tree_room : (0.797885 : ℝ) > √(2 / π) + 1e-10 := by
  rw [gt_iff_lt, ← lt_sub_iff_add_lt, Real.sqrt_lt' (by norm_num), div_lt_iff₀ pi_pos]
  linarith [Real.pi_gt_d20]

lemma scaled_mean {n : ℕ} (k : Fin n → ℤ) (hd : 0 < mass k) :
    0.875 * mass k ≤ √(π*mass k/2) * F (vec k) := by
  have hz : √(mass k)/√2 ≤ F (vec k) := szarek (vec k)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hz (sqrt_nonneg _))
  rw [← sqrt_div (by positivity),← sqrt_mul (by positivity)]
  apply le_sqrt_of_sq_le
  nlinarith only [pi_gt_d4,mul_pos hd hd]

lemma rounding_room : (314159265358979 : ℝ) ≤ (1-4e-16)^2 * (10^14 * π) := by
  linarith [Real.pi_gt_d20]

end Gap
end

#print axioms Gap.origin_room
#print axioms Gap.tree_room
#print axioms Gap.scaled_mean
#print axioms Gap.rounding_room

section
open Halfspace Halfspace.Two Halfspace.Two.Trees
namespace Gap
lemma tree_value {n : ℕ} {a : Fin n → ℝ} {row : Row} (h : MeshOK row) {f : ℕ → ℕ}
    (hf : ∀ jw ∈ row, (f jw.1 : ℝ) ≤ P * (1 - prodAt a jw.1))
    (hp : passes row f = true) : (0.797885 : ℝ) ≤ F a := by
  have ht : (797887000 : ℝ) * P ≤ accum f row := by
    exact_mod_cast of_decide_eq_true hp
  have he := ht.trans ((lin_bound hf).trans (mul_le_mul_of_nonneg_left (weighted_mean h a) Ppos.le))
  norm_num [B,P,allowance] at he
  unfold F
  linarith only [he]

#print axioms tree_value
end Gap
end
