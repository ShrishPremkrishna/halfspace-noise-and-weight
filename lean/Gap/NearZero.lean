import Gap.Main
import RegNoise.AssembleCompact
/-! # Every halfspace wins near correlation zero

`Regular` is the namespace of the noise theorems in the renamed copy. Its
definitions of the cube, signs, linear forms, means and stability are the
same terms as here, so the two sides meet by `rfl`. -/
open Real Finset Halfspace Halfspace.Two
namespace Gap

/-- One r₁ for every halfspace: any dimension, any unit normal, any threshold,
either value on ties. -/
def NearZeroGoal : Prop :=
  ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ r : ℝ, 0 < r → r ≤ r₁ →
    ∀ (n : ℕ) (a : Fin n → ℝ) (s b : ℝ), b = 1 ∨ b = -1 → ∑ i, a i ^ 2 = 1 →
      2 / π * arcsin r < Regular.Noise.stab r (Regular.Noise.threshold a s b)

lemma arcsin_le {r : ℝ} (h : 0 < r) (hr : r ≤ 1/2) : arcsin r ≤ r + r^3 := by
  have h2 : r^2 ≤ 1/4 := by nlinarith only [h,hr]
  have h3 : 0 < r^3 := by positivity
  have hx : r + r^3 ≤ 1 := by nlinarith only [h,hr,h2]
  rw [arcsin_le_iff_le_sin ⟨by linarith,by linarith⟩
    ⟨by linarith [pi_pos],by linarith [pi_gt_three]⟩]
  refine le_trans ?_ (sin_gt_sub_cube (x := r+r^3) (by positivity)).le
  have h4 : (1+r^2)^3 ≤ 4 := by
    refine (pow_le_pow_left₀ (by positivity) (show 1+r^2 ≤ 5/4 by linarith) 3).trans (by norm_num)
  have e : (r+r^3)^3 = r^3*(1+r^2)^3 := by ring
  rw [e]
  linarith only [mul_le_mul_of_nonneg_left h4 h3.le,h3]

/-- The coefficients of degree one alone. -/
lemma stab_ge {n : ℕ} {r : ℝ} (hr : 0 ≤ r) (v : Fin n → ℝ) :
    r * W v ≤ Regular.Noise.stab r (fun x => Real.sign (Regular.lin v x)) := by
  let f : (Fin n → Bool) → ℝ := fun x => Real.sign (Regular.lin v x)
  let g : Finset (Fin n) → ℝ := fun A => r^A.card * Regular.Noise.coeff f A^2
  have hg (A) : 0 ≤ g A := by positivity
  have hs : ∑ i, g {i} ≤ ∑ A, g A := by
    have e := Finset.sum_map univ ⟨fun i : Fin n => ({i} : Finset (Fin n)),Finset.singleton_injective⟩ g
    exact e.symm.trans_le (Finset.sum_le_univ_sum_of_nonneg hg)
  refine le_trans (le_of_eq ?_) hs
  rw [W,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hc : Regular.Noise.coeff f {i} = Ex fun x => Real.sign (lin v x) * sg (x i) := by
    unfold Regular.Noise.coeff Regular.Noise.walsh
    simp only [prod_singleton]
    rfl
  change _ = r^(({i} : Finset (Fin n)).card) * Regular.Noise.coeff f {i}^2
  rw [hc,card_singleton,pow_one]

/-- The odd lift of a strict affine form, with a large entry, beats 2/π. -/
lemma lift_ge {δ c : ℝ} (hδ : 0 < δ)
    (gap : ∀ (n : ℕ) (a : Fin n → ℝ), dot a a = 1 → Strict a →
      (∃ i, δ/√(1+δ^2) ≤ |a i|) → 2/π + c ≤ W a)
    {n : ℕ} (a : Fin n → ℝ) (s : ℝ) (ha : ∑ i, a i^2 = 1) (hi : ∃ i, δ ≤ |a i|)
    (hs : ∀ x, lin a x ≠ s) : 2/π + c ≤ W (Fin.cons (-s) a : Fin (n+1) → ℝ) := by
  let v : Fin (n+1) → ℝ := Fin.cons (-s) a
  have hd : dot v v = 1+s^2 := by
    rw [dot_self_eq,Fin.sum_univ_succ]
    simp only [v,Fin.cons_zero,Fin.cons_succ,ha]; ring
  have hv : v ≠ 0 := fun h => by
    have := (dot_self_eq_zero v).mpr h
    rw [hd] at this
    nlinarith only [this,sq_nonneg s]
  have hp := inv_pos.mpr (hat_pos hv)
  have hst : Strict v := strict_cons hs
  change _ ≤ W v
  rw [← W_smul v hp]
  apply gap _ _ (hat_self hv)
  · intro x
    rw [hat,lin_smul]
    exact mul_ne_zero hp.ne' (hst x)
  have key {u : ℝ} (h : δ^2*(1+s^2) ≤ u^2*(1+δ^2)) : δ/√(1+δ^2) ≤ |(√(dot v v))⁻¹*u| := by
    rw [abs_mul,abs_of_pos hp,hd,inv_mul_eq_div,div_le_div_iff₀ (by positivity) (by positivity)]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity),sq_abs]
    exact h
  by_cases h : δ ≤ |s|
  · refine ⟨0,key (u := -s) ?_⟩
    have := pow_le_pow_left₀ hδ.le h 2
    rw [sq_abs] at this
    nlinarith only [this]
  · obtain ⟨i,hi⟩ := hi
    refine ⟨i.succ,key (u := a i) ?_⟩
    have h1 := pow_le_pow_left₀ hδ.le hi 2
    have h2 := pow_le_pow_left₀ (abs_nonneg s) (not_le.mp h).le 2
    rw [sq_abs] at h1 h2
    nlinarith only [h1,mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg δ),h2,sq_nonneg δ,
      mul_nonneg (sub_nonneg.mpr h2) (sq_nonneg δ)]

theorem near_zero : NearZeroGoal := by
  obtain ⟨δ,hδ,small⟩ := Regular.Noise.regular_noise_compact (1/2) (by norm_num) (by norm_num)
  obtain ⟨c,hc,gap⟩ := main (δ/√(1+δ^2)) (by positivity)
  refine ⟨min (1/2) √(c/2),lt_min (by norm_num) (by positivity),?_⟩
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

#print axioms near_zero
end Gap
