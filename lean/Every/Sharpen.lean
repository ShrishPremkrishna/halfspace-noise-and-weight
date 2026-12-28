import Every.Permute
import Every.Quadratic
import Every.Chord

/-! The even quadratic test and the odd cubic terms lift to exactly the same degree. -/
noncomputable section
namespace Regular.Noise.Every
open Real Finset
variable {n : ℕ}

theorem lifted_band (g : Cube n → ℝ) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    r*((Ex g)^2 + first g + r^2 * middle g) ≤ stab r (lift g) := by
  let Y (A : Finset (Fin n)) :=
    (1+r)/2 * (r^A.card * coeff g A^2) - (1-r)/2 * ((-r)^A.card * coeff g A^2)
  have he : stab r (lift g) = ∑ A, Y A := by
    rw [stab_lift,stab,stab,mul_sum,mul_sum,← sum_sub_distrib]
  have h0 : Y ∅ = r*(Ex g)^2 := by simp [Y,coeff,walsh]; ring
  have h1 (i : Fin n) : Y {i} = r * coeff g {i}^2 := by simp [Y]; ring
  have hp (A) : 0 ≤ Y A := by
    unfold Y
    have ht := le_abs_self ((-r)^A.card)
    rw [abs_pow, abs_neg, abs_of_nonneg hr] at ht
    have hq : 0 ≤ r^A.card := by positivity
    have hh := mul_le_mul_of_nonneg_left ht (show 0 ≤ (1-r)/2 by linarith)
    linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (coeff g A)),
      mul_nonneg (mul_nonneg hr hq) (sq_nonneg (coeff g A))]
  have h2 : r^3 * middle g = ∑ A ∈ band n, Y A := by
    rw [middle,mul_sum]
    refine sum_congr rfl fun A h => ?_
    obtain ⟨l,u⟩ := (mem_filter.mp h).2
    unfold Y
    rcases (show A.card = 2 ∨ A.card = 3 by omega) with h|h <;> rw [h] <;> ring
  rw [he,sum_sets,h0,sum_congr rfl (fun i _ => h1 i),← mul_sum]
  have hs : band n ⊆ univ.filter (fun A : Finset (Fin n) => 2 ≤ A.card) :=
    fun A h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩
  have ht := h2.le.trans (sum_le_sum_of_subset_of_nonneg hs (fun A _ _ => hp A))
  unfold first
  linarith only [ht]

theorem ratio_bound (a : Fin n → ℝ) (s : ℝ) (hs : ∀ x, lin a x ≠ s)
    {b : ℝ} (hb : 0 ≤ b) (hm : (1+b)*dot a a ≤ s^2) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    let g := row a s
    let d := energy g
    r*((1-d)^2 + (1+b)*d^2 + r^2 * (b^2*d^2/2)) ≤ stab r (lift g) := by
  intro g d
  refine le_trans ?_ (lifted_band g hr hr')
  apply mul_le_mul_of_nonneg_left _ hr
  rw [show (Ex g)^2 = (1-d)^2 from (row_bounds a s hs).1]
  exact add_le_add (add_le_add le_rfl (row_ratio a s hs hm).2)
    (mul_le_mul_of_nonneg_left (middle_ratio a s hs hb hm) (sq_nonneg _))

lemma nineteen_low {r d : ℝ} (hr : 0 < r) (hr' : r ≤ 1/2) :
    G r < r*((1-d)^2+(1+0.9)*d^2+r^2*(0.9^2*d^2/2)) := by
  refine (arc_chord hr hr').trans_lt (mul_lt_mul_of_pos_left ?_ hr)
  have hl : 2/π ≤ (1-d)^2+1.9*d^2 := by
    linarith only [const_pi,sq_nonneg (d-10/29)]
  have hh : 2/3 < (1-d)^2+1.9*d^2+(1/4)*(0.9^2*d^2/2) := by
    linarith only [sq_nonneg (d-1/3.00125)]
  linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ 1-4*r^2 by nlinarith),
    mul_lt_mul_of_pos_left hh (show 0 < 4*r^2 by positivity)]

lemma nineteen_medium {q d : ℝ} (hl : 0.2 ≤ q) (hu : q ≤ 0.5) (hd : 1/2 ≤ d) :
    let r := 1-2*q^2
    G r < r*((1-d)^2+(1+0.9)*d^2+r^2*(0.9^2*d^2/2)) := by
  intro r
  have A := sub_nonneg.mpr hl
  have B := sub_nonneg.mpr hu
  have h : (0:ℝ) < 1/1000000 +
    (54469/18225) * (q-0.2)^0 * (0.5-q)^6 +
    (278282/1215) * (q-0.2)^1 * (0.5-q)^5 +
    (362746/405) * (q-0.2)^2 * (0.5-q)^4 +
    (5070643/3645) * (q-0.2)^3 * (0.5-q)^3 +
    (511763/486) * (q-0.2)^4 * (0.5-q)^2 +
    (31171/81) * (q-0.2)^5 * (0.5-q)^1 +
    (153121/2916) * (q-0.2)^6 * (0.5-q)^0 := by positivity
  have hh : G r < r*(0.725+0.10125*r^2) := by
    unfold r
    linarith only [h,arc_high (by linarith : 0 < q) (by linarith)]
  refine hh.trans_le (mul_le_mul_of_nonneg_left ?_ (by unfold r; nlinarith))
  linarith only [mul_nonneg (sq_nonneg r) (show 0 ≤ d^2-1/4 by nlinarith),
    hd, sq_nonneg (d-1/2)]

lemma small_q {q : ℝ} (hl : 0 < q) (hu : q ≤ 0.2) :
    G (1-2*q^2) < (1-2*q^2)*(1-2*q*(0.5838-0.53*q)) := by
  have B := sub_nonneg.mpr hu
  have h : (0:ℝ) < 1/1000000 +
    (52799/8000) * q^0 * (0.2-q)^3 +
    (64397/8000) * q^1 * (0.2-q)^2 +
    (4269/1600) * q^2 * (0.2-q)^1 +
    (1267/8000) * q^3 * (0.2-q)^0 := by positivity
  linarith only [mul_pos hl h, arc_high hl (by linarith)]

lemma nineteen_high (a : Fin n → ℝ) (s : ℝ) (hs : ∀ x, lin a x ≠ s)
    (hm : 1.9*dot a a ≤ s^2) {q : ℝ} (hl : 0 < q) (hu : q ≤ 0.2) :
    G (1-2*q^2) < stab (1-2*q^2) (lift (row a s)) := by
  let g := row a s
  have hd : energy g ≤ 0.53 := by
    have h : 1.9*energy g ≤ 1 := (row_ratio a s hs hm).1
    linarith
  have hv := (first_le g).trans hd
  obtain ⟨y,hy,he⟩ := residual_bounds a s 0.8 hs hl (by linarith) (by norm_num)
  have hy' : y ≤ 0.119 := by
    apply le_of_sq_le_sq _ (by norm_num)
    have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl.le hu 4)
      (sub_nonneg.mpr (first_le g))
    change y^2 ≤ 2/3*((1-0.8)^2*first g+4*q^4*(energy g-first g)) at hy
    linarith only [hy,hh,hv,hd]
  have hk : k0*√(first g) ≤ 0.581 + 0.54*(first g-0.53) := by
    have hp := first_nn g
    apply le_of_sq_le_sq _ (by linarith)
    rw [mul_pow,sq_sqrt hp,k0_sq]
    linarith only [mul_le_mul_of_nonneg_right const_pi hp,hv,sq_nonneg (first g-0.53)]
  have hr : 0 ≤ 1-2*q^2 := by nlinarith
  refine (small_q hl hu).trans_le (le_trans ?_ (lift_gain g hr (by nlinarith)))
  apply mul_le_mul_of_nonneg_left _ hr
  have hw : y+0.8*(k0*√(first g))-q*first g ≤ 0.5838-0.53*q := by
    linarith only [hy',hk,mul_nonneg (show 0 ≤ 0.432-q by linarith) (sub_nonneg.mpr hv)]
  change 1-stab (1-2*q^2) g ≤ 2*q*(y+0.8*(k0*√(first g))) at he
  linarith only [he,mul_le_mul_of_nonneg_left hw hl.le]

end Regular.Noise.Every
