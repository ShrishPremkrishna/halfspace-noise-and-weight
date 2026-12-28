import Every.Residual
import Every.BiasScalar

noncomputable section
namespace Regular.Noise.Every
open Real Finset
variable {n : ℕ}

lemma first_le (g : Cube n → ℝ) : first g ≤ energy g := by
  have he : stab 1 (oddPart g) = energy g := by
    simp only [stab, one_pow, one_mul, energy, sq, parseval]
  have h := linear_bound (oddPart g) (by norm_num : (0:ℝ) ≤ 1)
  rw [he, one_mul, show first (oddPart g) = first g by simp only [first, coeff_odd_single]] at h
  linarith [sq_nonneg (Ex (oddPart g))]

lemma bias_tangent (a : Fin n → ℝ) (s : ℝ) (hs : ∀ x, lin a x ≠ s)
    (hd : energy (row a s) ≤ 1/2)
    {q b Q : ℝ} (hq : 0 < q) (hq' : q ≤ 1/2) (hqQ : q ≤ Q)
    (hb : 0 ≤ b) (hb' : b < 1)
    (hQ : 2*0.5774*(1-b)*(Q-b*0.5643) ≤ 2/3*((1-b)^2-4*Q^4)) :
    (1-2*q^2)*(1-2*q*(b*0.5643+(1-b)*0.5774-q/2)) ≤
      stab (1-2*q^2) (lift (row a s)) := by
  let g := row a s
  obtain ⟨y,hy,he⟩ := residual_bounds a s b hs hq hq' hb
  have ht := tangents (first_nn g) (first_le g) hd hq.le hqQ hb hb' hQ hy
  change y + b*(k0*√(first g)) - q*first g ≤ _ at ht
  have hr : 0 ≤ 1-2*q^2 := by nlinarith
  refine le_trans ?_ (lift_gain g hr (by nlinarith))
  apply mul_le_mul_of_nonneg_left _ hr
  change 1-stab (1-2*q^2) g ≤ 2*q*(y+b*(k0 * √(first g))) at he
  linarith only [he,mul_le_mul_of_nonneg_left ht hq.le]

lemma bias_short (a : Fin n → ℝ) (s : ℝ) (hs : ∀ x, lin a x ≠ s)
    (hd : energy (row a s) ≤ 1/2)
    {q : ℝ} (hq : 0 < q) (hq' : q < 0.5) (hl : 0.455 ≤ q) :
    G (1-2*q^2) < stab (1-2*q^2) (lift (row a s)) := by
  let g := row a s
  have hu : q ≤ 1/2 := by linarith
  obtain ⟨y,hy,he⟩ := residual_bounds a s 0 hs hq hu le_rfl
  simp only [sub_zero, one_pow, one_mul, zero_mul, add_zero] at hy he
  have h := unrestricted hd hy
  have hr : 0 ≤ 1-2*q^2 := by nlinarith
  have hw : 0 < 1-4*q^4 := by linarith [pow_le_pow_left₀ hq.le hu 4]
  have ha : q^2 + q*(1-2*q^2)*(y-q*first g) < upper q := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 6*(1-4*q^4) by positivity)
    have hh := (mul_le_mul_of_nonneg_left h hr).trans_lt (bias_end hl hq')
    change (1-2*q^2)*(6*q*(1-4*q^4)*(y-q*first g)) < 6*(1-4*q^4)*(upper q-q^2) at hh
    linarith only [hh]
  refine (arc_end (by linarith) hq'.le).trans_lt (lt_of_lt_of_le ?_ (lift_gain g hr (by nlinarith)))
  change 1-stab (1-2*q^2) g ≤ 2*q*y at he
  linarith only [ha,mul_le_mul_of_nonneg_left he hr]

theorem bias_q (a : Fin n → ℝ) (s : ℝ) (hs : ∀ x, lin a x ≠ s)
    (hd : energy (row a s) ≤ 1/2)
    {q : ℝ} (hq : 0 < q) (hq' : q < 0.5) :
    G (1-2*q^2) < stab (1-2*q^2) (lift (row a s)) := by
  have hu : q ≤ 1/2 := by linarith
  rcases le_total q 0.41 with h|h
  · have ht := bias_tangent a s hs hd hq hu h (b := 0.5) (by norm_num) (by norm_num) (by norm_num)
    refine (arc_high hq hu).trans_lt (lt_of_lt_of_le ?_ ht)
    rcases le_total q 0.30 with k|k
    · linarith only [mul_lt_mul_of_pos_left (bias_left hq.le k) hq]
    · linarith only [mul_lt_mul_of_pos_left (bias_0 k h) hq]
  rcases le_total q 0.435 with k|k
  · have ht := bias_tangent a s hs hd hq hu k (b := 0.35) (by norm_num) (by norm_num) (by norm_num)
    refine (arc_end h hq'.le).trans_lt (lt_of_lt_of_le ?_ ht)
    unfold upper; linarith only [bias_1 h k]
  rcases le_total q 0.455 with j|j
  · have ht := bias_tangent a s hs hd hq hu j (b := 0.15) (by norm_num) (by norm_num) (by norm_num)
    refine (arc_end h hq'.le).trans_lt (lt_of_lt_of_le ?_ ht)
    unfold upper; linarith only [bias_2 k j]
  exact bias_short a s hs hd hq hq' j

end Regular.Noise.Every
