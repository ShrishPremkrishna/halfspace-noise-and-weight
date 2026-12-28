import Near.Regular
import Near.Surplus

/-! On the compact range, a lower comparison with a linear loss in the
distance to one half. Below the explicit cutoff there is no loss. -/
noncomputable section
namespace Near
open Real Finset Regular Regular.Noise
variable {n : ℕ} {r : ℝ}

lemma coeff_budget {f : Cube n → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    ∑ A, coeff f A ^ 2 ≤ 1 := by
  have he : stab 1 f ≤ 1 := by
    rw [stab_eq_kernel]
    conv_rhs => rw [← Ex_const (n := n) 1]
    refine Ex_mono fun x => ?_
    change f x * T 1 f x ≤ 1
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul (hf x)
      (T_abs_bound (t := 1) (by norm_num) hf x) (abs_nonneg _) zero_le_one
  simpa only [stab, one_pow, one_mul] using he

lemma degree_deriv (hr : 0 ≤ r) (hr' : r ≤ 3/5) (k : ℕ) :
    (k:ℝ) * r^(k-1) ≤ 3 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h := mul_le_mul ih hr' hr (by norm_num)
    have hh := pow_le_one₀ hr (show r ≤ 1 by linarith) (n := k)
    rw [Nat.cast_succ, Nat.succ_sub_one, add_mul, one_mul]
    cases k with
    | zero => norm_num
    | succ k =>
      rw [Nat.succ_sub_one] at h
      rw [pow_succ] at hh ⊢
      linarith only [h,hh]

def Dstab (f : Cube n → ℝ) (r : ℝ) :=
  ∑ A : Finset (Fin n), (A.card:ℝ) * r^(A.card-1) * coeff f A ^ 2

lemma stab_deriv (f : Cube n → ℝ) (r : ℝ) :
    HasDerivAt (fun u => stab u f) (Dstab f r) r := by
  unfold stab Dstab
  exact HasDerivAt.fun_sum fun A _ => (hasDerivAt_pow A.card r).mul_const _

lemma Dstab_bound {f : Cube n → ℝ} (hf : ∀ x, |f x| ≤ 1)
    (hr : 0 ≤ r) (hr' : r ≤ 3/5) : |Dstab f r| ≤ 3 := by
  rw [abs_of_nonneg (show 0 ≤ Dstab f r from sum_nonneg fun _ _ => by positivity)]
  calc
    _ ≤ ∑ A, 3 * coeff f A ^ 2 :=
      sum_le_sum fun A _ => mul_le_mul_of_nonneg_right (degree_deriv hr hr' _) (sq_nonneg _)
    _ ≤ 3 := by rw [← mul_sum]; linarith only [coeff_budget hf]

def DG (r : ℝ) : ℝ := (2/π) * (1 / √(1-r^2))

lemma G_deriv (hr : 2/5 ≤ r) (hr' : r ≤ 3/5) : HasDerivAt G (DG r) r :=
  (hasDerivAt_arcsin (by linarith) (by linarith)).const_mul _

lemma DG_bound (hr : 2/5 ≤ r) (hr' : r ≤ 3/5) : |DG r| ≤ 2 := by
  have hd : 1/2 ≤ √(1-r^2) := (le_sqrt (by norm_num) (by nlinarith)).mpr (by nlinarith)
  rw [abs_of_nonneg (show 0 ≤ DG r by unfold DG; positivity)]
  have h : 2/π ≤ 1 := (div_le_iff₀ pi_pos).mpr (by linarith [pi_gt_three])
  have he : 1/√(1-r^2) ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  exact (mul_le_of_le_one_left (by positivity) h).trans he

theorem variation {f : Cube n → ℝ} (hf : ∀ x, |f x| ≤ 1)
    (hr : 2/5 ≤ r) (hr' : r ≤ 3/5) :
    |(stab r f - G r) - (stab (1/2) f - 1/3)| ≤ 5 * |r - 1/2| := by
  let J := Set.Icc (2/5:ℝ) (3/5)
  have hd (u) (hu : u ∈ J) : HasDerivAt (fun t => stab t f - G t) (Dstab f u - DG u) u :=
    (stab_deriv f u).sub (G_deriv hu.1 hu.2)
  have hb (u) (hu : u ∈ J) : ‖Dstab f u - DG u‖ ≤ 5 := by
    rw [Real.norm_eq_abs]
    have h := Dstab_bound hf ((by norm_num : (0:ℝ) ≤ 2/5).trans hu.1) hu.2
    exact (abs_sub _ _).trans (by linarith only [DG_bound hu.1 hu.2, h])
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (hd u hu).hasDerivWithinAt) hb (convex_Icc _ _)
    (show (1/2:ℝ) ∈ J from ⟨by norm_num,by norm_num⟩) (show r ∈ J from ⟨hr,hr'⟩)
  simpa only [Real.norm_eq_abs, show G (1/2) = 1/3 from Third.gaussian] using he

/-- Only the side of variation that can destroy the surplus is needed.
Small normals have a uniform positive fourth-power surplus across the range. -/
theorem lower_line (hr : 2/5 ≤ r) (hr' : r ≤ 3/5)
    {a : Fin n → ℝ} (ha : ∑ i, a i^2 = 1) (hs : ∀ x, lin a x ≠ 0) :
    G r + (1/51539607552 - 5 * 10^172 * |r-1/2|) * mass4 a ≤
      stab r (fun x => Real.sign (lin a x)) := by
  have hm := mass4_nonneg a
  by_cases h : ∀ i, |a i| ≤ 1/10^43
  · refine le_trans ?_ (regular_lower hr hr' ha h hs)
    rw [div_eq_mul_one_div (mass4 a), mul_comm (mass4 a)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (by linarith only [abs_nonneg (r-1/2)]) hm)
  push Not at h
  obtain ⟨i,hi⟩ := h
  have hq := pow_le_pow_left₀ (by positivity) hi.le 4
  rw [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ a i ^ 4)] at hq
  have he : a i ^ 4 ≤ mass4 a :=
    single_le_sum (f := fun i => a i ^ 4) (fun _ _ => by positivity) (mem_univ i)
  have h₀ : 1 ≤ 10^172 * mass4 a := by linarith only [he,hq]
  let f := fun x => Real.sign (lin a x)
  have hl := (abs_le.mp (variation (f := f) (fun x => sign_bound _) hr hr')).1
  have h₁ : 1/3 + mass4 a / 51539607552 ≤ stab (1/2) f := strict_surplus ha hs
  change _ ≤ stab r f
  linarith only [hl,h₁,mul_le_mul_of_nonneg_right h₀ (abs_nonneg (r-1/2))]

#print axioms lower_line

end Near
