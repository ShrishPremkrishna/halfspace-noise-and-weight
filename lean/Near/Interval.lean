import Near.GapDerivative
import RegNoise.KernelThreshold

/-! Affine signs, with no assumptions on coefficients or threshold. -/
noncomputable section
namespace Near
open Regular Regular.Noise Real
variable {n : ℕ} {r : ℝ}

lemma range_of_near (hr : |r-1/2| ≤ 1/10^22) : 2/5 ≤ r ∧ r ≤ 3/5 := by
  obtain ⟨h,h'⟩ := abs_le.mp hr
  constructor <;> linarith

lemma root_window (hr : |r-1/2| ≤ 1/10^22) :
    √r ∈ Set.Icc (2/3:ℝ) (18/25) := by
  obtain ⟨h,h'⟩ := abs_le.mp hr
  constructor
  · exact (le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  · exact (sqrt_le_left (by norm_num)).mpr (by linarith)

lemma root_distance (hr : |r-1/2| ≤ 1/10^22) : |√(1/2:ℝ) - √r| ≤ 1/10^22 := by
  have h₀ := root_window hr
  have h₁ := root_window (r := 1/2) (by norm_num)
  have hr₀ : 0 ≤ r := by linarith [(range_of_near hr).1]
  have h₂ : 1 ≤ √(1/2:ℝ) + √r := by linarith [h₀.1,h₁.1]
  refine le_trans (le_mul_of_one_le_right (abs_nonneg _) h₂) ?_
  rw [← abs_of_nonneg (show 0 ≤ √(1/2:ℝ) + √r by positivity), ← abs_mul,
    show (√(1/2:ℝ) - √r) * (√(1/2:ℝ) + √r) = √(1/2:ℝ)^2 - √r^2 by ring, sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2), sq_sqrt hr₀, abs_sub_comm]
  exact hr

lemma interior_bound {a : Fin n → ℝ} (ha : ∑ i, a i^2 = 1) (hs : ∀ x, lin a x ≠ 0)
    (hb : 1/10^172 ≤ mass4 a) {t s : ℝ} (ht : t ∈ Set.Icc (2/3:ℝ) (18/25))
    (hs' : s ∈ Set.Icc (2/3:ℝ) (18/25)) (hsq : s^2 = 1/2)
    (hd : |s-t| ≤ 1/10^22) : mass4 a / 10^11 ≤ gapCurve a t := by
  let I := Set.uIcc t s
  have hw (x) (hx : x ∈ I) : x ∈ window ∧ x ≤ 18/25 := by
    have hh := Set.uIcc_subset_Icc ht hs' hx
    exact ⟨⟨hh.1,by linarith [hh.2]⟩,hh.2⟩
  have hg (x) (hx : x ∈ I) := gap_deriv (hw x hx).1 a
  obtain ⟨z,hz,hmax⟩ := isCompact_uIcc.exists_isMaxOn
    (show I.Nonempty from ⟨t,Set.left_mem_uIcc⟩)
    (show ContinuousOn (gapCurve a) I from fun x hx => (hg x hx).continuousAt.continuousWithinAt)
  have h₀ : mass4 a / 51539607552 ≤ gapCurve a s := by
    rw [gapCurve,hsq,show G (1/2) = 1/3 from Third.gaussian,le_sub_iff_add_le,add_comm]
    exact strict_surplus ha hs
  have h₁ := h₀.trans (hmax Set.right_mem_uIcc)
  let K := 30006 * gapCurve a z + 66000000000 * mass4 a
  have hk (u) (hu : u ∈ I) : ‖gapPrime a u‖ ≤ K := by
    rw [Real.norm_eq_abs]
    refine le_trans (gap_deriv_bound (hw u hu).1 (hw u hu).2 ha hb) ?_
    exact add_le_add (mul_le_mul_of_nonneg_left (hmax hu) (by norm_num)) le_rfl
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (hg u hu).hasDerivWithinAt) hk (convex_uIcc t s)
    (show t ∈ I from Set.left_mem_uIcc) hz
  simp only [Real.norm_eq_abs] at he
  have hm := (le_abs_self _).trans (he.trans (mul_le_mul_of_nonneg_left
    ((Set.abs_sub_left_of_mem_uIcc hz).trans hd) ((norm_nonneg _).trans (hk z hz))))
  unfold K at hm
  linarith only [hm,h₁,mass4_nonneg a]

theorem near_unit (hr : |r-1/2| ≤ 1/10^22) {a : Fin n → ℝ}
    (ha : ∑ i, a i ^ 2 = 1) (hs : ∀ x, lin a x ≠ 0) :
    G r + mass4 a / 10^11 ≤ stab r (fun x => Real.sign (lin a x)) := by
  obtain ⟨h,h'⟩ := range_of_near hr
  by_cases hb : 1/10^172 ≤ mass4 a
  · have he := interior_bound ha hs hb (root_window hr)
      (root_window (r := 1/2) (by norm_num)) (sq_sqrt (by norm_num)) (root_distance hr)
    rw [gapCurve, sq_sqrt (by linarith : 0 ≤ r), le_sub_iff_add_le,add_comm] at he
    exact he
  have hmax (i) : |a i| ≤ 1/10^43 := by
    by_contra! hi
    have hq := pow_le_pow_left₀ (by positivity) hi.le 4
    rw [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ a i ^ 4)] at hq
    have he : a i ^ 4 ≤ mass4 a :=
      Finset.single_le_sum (f := fun i => a i ^ 4) (fun _ _ => by positivity) (Finset.mem_univ i)
    exact hb (by linarith only [he,hq])
  refine le_trans ?_ (regular_lower h h' ha hmax hs)
  linarith only [mass4_nonneg a]

theorem near_strict (hr : |r-1/2| ≤ 1/10^22) (a : Fin n → ℝ) (hs : ∀ x, lin a x ≠ 0) :
    G r < stab r (fun x => Real.sign (lin a x)) := by
  have hp : 0 < dot a a := by
    refine lt_of_le_of_ne (dot_self_nonneg a) ?_
    intro h
    have ha := (dot_self_eq_zero a).mp h.symm
    exact hs (fun _ => true) (by rw [ha, lin_zero])
  let c := (√(dot a a))⁻¹
  have hc : 0 < c := by unfold c; positivity
  have hunit : ∑ i, (c • a) i ^ 2 = 1 := by
    rw [← dot_self_eq, dot_smul_left, dot_smul_right, ← mul_assoc, ← sq, show c =
      (√(dot a a))⁻¹ from rfl, inv_pow, sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  have he := near_unit hr hunit (fun x => by rw [lin_smul]; exact mul_ne_zero hc.ne' (hs x))
  rw [stab_sign_smul _ _ hc] at he
  exact lt_of_lt_of_le (lt_add_of_pos_right _ (div_pos (mass4_pos _ hunit) (by positivity))) he

theorem near_affine (hr : |r-1/2| ≤ 1/10^22) (a : Fin n → ℝ) (s b : ℝ)
    (hb : b = 1 ∨ b = -1) : G r < stab r (threshold a s b) := by
  obtain ⟨h,h'⟩ := range_of_near hr
  obtain ⟨t,_,ht,hf⟩ := threshold_shift a s b hb (show (0:ℝ) < 1 by norm_num)
  rw [hf]
  refine lt_of_lt_of_le ?_ (stab_lift_le (r := r) (by linarith) (by linarith) _)
  rw [lift_sign]
  apply near_strict hr
  intro x
  have e := lin_cons (Fin.cons (-t) a : Fin (n+1) → ℝ) (x 0) (Fin.tail x)
  rw [Fin.cons_self_tail] at e
  rw [e, Fin.cons_zero, Fin.tail_cons]
  cases x 0
  · have he := ht (neg (Fin.tail x))
    rw [lin_neg] at he
    change -t * (-1) + _ ≠ 0
    intro hh; apply he; linarith
  · change -t * 1 + _ ≠ 0
    intro hh; apply ht (Fin.tail x); linarith

#print axioms near_affine

end Near
