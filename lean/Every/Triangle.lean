import Every.Gram
import Every.Score

/-! The variable triangle controls the odd part of an affine row. -/
noncomputable section
namespace Regular.Noise.Every
open Finset Third
variable {n : ℕ}

lemma mixed_odd (p : ℝ) (g : Cube n → ℝ) (a : Fin n → ℝ) :
    pair (gram (weights p) binary (ternary p)) (oddPart g) (sparse a) =
      pair (gram (weights p) binary (ternary p)) g (sparse a) := by
  have h : avg (bits p) (fun t => g (neg (Prod.fst ∘ t)) * sparse a (flip ∘ (diff ∘ t))) =
      pair (gram (weights p) binary (ternary p)) g (sparse a) := by
    apply push (bits p) (fun xy => !xy.1) (Third.flip ∘ diff)
    intro x y
    cases x <;> fin_cases y <;>
      norm_num [bits,diff,Third.flip,gram,weights,binary,ternary,Third.val,sg,Fin.sum_univ_succ,
        Fintype.sum_prod_type,Fintype.sum_bool] <;> ring
  simp only [sparse_odd, mul_neg, avg_neg] at h
  rw [← mixed_left] at h
  rw [← mixed_left, ← mixed_left]
  simp only [oddPart, div_mul_eq_mul_div, sub_mul, avg, mul_div_assoc', mul_sub,
    ← sum_div, sum_sub_distrib] at *
  linarith

lemma mixed_identity (p : ℝ) (a : Fin n → ℝ) (s : ℝ) (hs : ∀ x, lin a x ≠ s) :
    1 - stab (1-2*p) (row a s) =
      2 * pair (gram (weights p) binary (ternary p)) (oddPart (row a s)) (sparse a) := by
  let f := row a s
  have hf (x) : f x = cut s 1 (score a x) := by
    change Real.sign (lin a x - s) = cut s 1 (lin a x)
    rw [cut, ite_eq_right (hs x)]
  have point (t : Vec n (Bool × Bool)) :
      1 - f (Prod.fst ∘ t) * f (Prod.snd ∘ t) =
        f (Prod.fst ∘ t) * sparse a (diff ∘ t) +
        f (Prod.snd ∘ t) * sparse a (Third.flip ∘ (diff ∘ t)) := by
    rw [sparse_odd, mul_neg, ← sub_eq_add_neg, ← sub_mul, score_diff, hf, hf]
    exact cut_identity _ _ s 1 (Or.inl rfl)
  have h := congrArg (avg (bits p)) (funext point)
  rw [avg_sub, avg_const _ (bits_sum p), bit_stab, avg_add, mixed_left, mixed_right, ← two_mul] at h
  rw [mixed_odd]
  exact h

theorem gram_cs {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/2) (g : Cube n → ℝ) (a : Fin n → ℝ) :
    pair (gram (weights p) binary (ternary p)) g (sparse a) ^ 2 ≤
      pair (gram (weights p) binary binary) g g *
      pair (gram (weights p) (ternary p) (ternary p)) (sparse a) (sparse a) := by
  rw [factor, factor, factor]
  unfold avg
  have hw (t : Vec n (Fin 3)) : 0 ≤ ∏ i, weights p (t i) :=
    prod_nonneg fun _ _ => weights_nn hp hp' _
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun t _ => ?_) (fun t _ => ?_) (fun t _ => ?_)
  · exact mul_nonneg (hw t) (mul_self_nonneg _)
  · exact mul_nonneg (hw t) (mul_self_nonneg _)
  · exact le_of_eq (by ring)

theorem triangle_loss {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/2)
    (a : Fin n → ℝ) (s : ℝ) (hs : ∀ x, lin a x ≠ s) :
    let g := row a s
    (1-stab (1-2*p) g)^2 ≤ 4/3 * stab (2*p) (oddPart g) := by
  intro g
  have h := gram_cs hp hp' (oddPart g) a
  rw [gram_stab] at h
  have hn : 0 ≤ stab (2*p) (oddPart g) := sum_nonneg fun _ _ => by positivity
  have he := h.trans (mul_le_mul_of_nonneg_left (sparse_triangle hp hp' a) hn)
  rw [show 1-stab (1-2*p) g = _ from mixed_identity p a s hs]
  linarith

lemma coeff_odd_single (g : Cube n → ℝ) (i : Fin n) :
    coeff (oddPart g) {i} = coeff g {i} := by
  rw [coeff_single, coeff_single, odd_test g _ (fun x => sg_neg x i)]

lemma coeff_odd_even (g : Cube n → ℝ) (A : Finset (Fin n)) (h : Even A.card) :
    coeff (oddPart g) A = 0 := by
  have hw (x : Cube n) : walsh A (neg x) = walsh A x := by
    simp only [walsh, (show ∀ i, sg (neg x i) = (-1 : ℝ) * sg (x i) by intro i; rw [sg_neg, neg_one_mul]), prod_mul_distrib, prod_const, h.neg_one_pow, one_mul]
  have ho (x : Cube n) : oddPart g (neg x) = -oddPart g x := by
    have hn : neg (neg x) = x := by funext i; simp [neg]
    rw [oddPart, hn, oddPart]; ring
  have he := Ex_equiv neg (fun x => oddPart g x * walsh A x)
  simp only [ho, hw, neg_mul, Ex_neg] at he
  unfold coeff
  linarith

lemma odd_stability (g : Cube n → ℝ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    stab t (oddPart g) ≤ t * first g + t^3 * (energy g - first g) := by
  have he : energy g = ∑ A, coeff (oddPart g) A ^ 2 := by
    simp only [energy, sq, parseval]
  rw [stab, he, sum_sets, sum_sets (fun A => coeff (oddPart g) A ^ 2)]
  have hz := coeff_odd_even g ∅ (by simp)
  simp only [hz, coeff_odd_single, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add,
    card_singleton, pow_one, ← mul_sum, first, add_sub_cancel_left]
  apply add_le_add le_rfl
  rw [mul_sum]
  refine sum_le_sum fun A hA => ?_
  have ha := (mem_filter.mp hA).2
  by_cases h : A.card = 2
  · rw [coeff_odd_even g A (by rw [h]; decide)]
    simp
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ht ht' (by omega)) (sq_nonneg _)

end Regular.Noise.Every
