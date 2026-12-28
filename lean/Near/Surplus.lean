import Near.Good

/-! An explicit fourth-power surplus at one half. -/
noncomputable section
namespace Near
open Third Finset
variable {n : ℕ}

def fair (_ : Bool) : ℝ := 1/2
lemma fair_sum : ∑ x, fair x = 1 := by norm_num [fair]
lemma fair_nn (x) : 0 ≤ fair x := by norm_num [fair]

def singletonCoeff (f : Vec n Bool → ℝ) (i : Fin n) :=
  avg fair (fun x => f x * bit (x i))

lemma singleton_gain (f : Vec n Bool → ℝ) :
    1/2 * (∑ i, singletonCoeff f i ^ 2) ≤ ThirdChallenge.stability f := by
  rw [mul_sum, ThirdChallenge.stability]
  refine sum_le_sum_of_injOn (fun i : Fin n => ({i} : Finset (Fin n)))
    (fun i _ j _ he => by simpa using he) (subset_univ _) ?_ ?_
  · intro i _
    simp only [singletonCoeff, avg, fair, prod_const, card_univ, Fintype.card_fin,
      card_singleton, pow_one, prod_singleton, ← mul_sum, div_pow, one_pow, bit]
    apply le_of_eq; ring
  · exact fun _ _ _ => by positivity

lemma score_gain (a : Fin n → ℝ) (b : ℝ) :
    ∑ i, a i * singletonCoeff (half a 0 b) i = avg fair (fun x => |score a x|) := by
  simp only [singletonCoeff, ← scale]
  rw [← avsum fair _ (fun i x => a i * (half a 0 b x * bit (x i)))]
  refine avcongr fun x => ?_
  have e : ∑ i, a i * (half a 0 b x * bit (x i)) = half a 0 b x * score a x := by
    rw [score, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [e, half, cut, sub_zero]
  rcases lt_trichotomy (score a x) 0 with h|h|h
  · simp [h.ne, Real.sign_of_neg h, abs_of_neg h]
  · simp [h]
  · simp [h.ne', Real.sign_of_pos h, abs_of_pos h]

lemma abs_score (a : Fin n → ℝ) (i : Fin n) :
    |a i| ≤ avg fair (fun x => |score a x|) := by
  rw [replace fair fair_sum i, ← avg_const (n := n) fair fair_sum |a i|]
  apply avg_mono fair_nn
  intro x
  let t := ∑ j ∈ univ.erase i, a j * bit (x j)
  have e (z : Bool) : score a (Function.update x i z) = a i * bit z + t := by
    rw [score, ← add_sum_erase _ _ (mem_univ i), Function.update_self]
    exact congrArg (_ + ·) (sum_congr rfl fun j hj => by
      rw [Function.update_of_ne (mem_erase.mp hj).1])
  rw [Fintype.sum_bool,e,e]
  have he := abs_sub (a i + t) (-a i + t)
  rw [show a i + t - (-a i + t) = 2 * a i by ring, abs_mul, abs_of_pos (by norm_num :
    (0:ℝ) < 2)] at he
  norm_num [fair,bit]
  linarith

lemma dominant {a : Fin n → ℝ} (ha : mass a univ = 1) (b : ℝ) (i : Fin n) :
    a i ^ 2 / 2 ≤ ThirdChallenge.stability (half a 0 b) := by
  have he := abs_score a i
  rw [← score_gain a b] at he
  have hq := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at hq
  have hc := sum_mul_sq_le_sq_mul_sq univ a (singletonCoeff (half a 0 b))
  rw [show ∑ j, a j ^ 2 = 1 from ha, one_mul] at hc
  linarith only [hq,hc,singleton_gain (half a 0 b)]

/-- At threshold zero either fixed tie sign is allowed. -/
theorem surplus {a : Fin n → ℝ} (ha : ∑ i, a i ^ 2 = 1) (b : ℝ)
    (hb : b = 1 ∨ b = -1) :
    1/3 + (∑ i, a i ^ 4) / 51539607552 ≤ ThirdChallenge.stability (half a 0 b) := by
  change 1/3 + fourth a univ / 51539607552 ≤ _
  change mass a univ = 1 at ha
  by_cases h : ∀ i, a i ^ 2 ≤ 4/5
  · linarith only [mixed_gain ha h (half a 0 b), with_residual a 0 b hb,
      show 0 ≤ (5/8:ℝ)^n by positivity]
  · push Not at h
    obtain ⟨i,hi⟩ := h
    linarith only [hi,dominant ha b i, fourth_le ha]

theorem strict_surplus {a : Fin n → ℝ} (ha : ∑ i, a i ^ 2 = 1)
    (hs : ∀ x, score a x ≠ 0) :
    1/3 + (∑ i, a i ^ 4) / 51539607552 ≤
      ThirdChallenge.stability (fun x => Real.sign (score a x)) := by
  have e : (fun x => Real.sign (score a x)) = half a 0 1 := by
    funext x; simp [half, cut, hs x]
  rw [e]
  exact surplus ha 1 (Or.inl rfl)

#print axioms surplus
#print axioms strict_surplus

end Near
