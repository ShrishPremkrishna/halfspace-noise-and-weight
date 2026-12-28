import Near.Skew
import Near.Edges

/-! The conditional interpolation, used also for the second derivative. -/
noncomputable section
namespace Near
open Real Finset Regular Regular.Noise
variable {n : ℕ} {a : Fin n → ℝ} {t s : ℝ}

lemma abs_window (ht : t ∈ window) : |t| ≤ 1 := by
  rw [abs_of_pos (window_pos ht)]; linarith [ht.2]

lemma heat7 (ht : t ∈ window) (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 7)
    (b z : ℝ) (hs : |s| ≤ 1) : |heat j t b s z| ≤ 1200 := by
  refine (heat_small (window_pos ht).le ht.2 j hj (by omega) b s z hs).trans ?_
  rw [ite_eq_left hj',gdCap,ite_eq_left (by omega : j-1 ≤ 6)]
  split_ifs <;> norm_num

lemma heat8 (ht : t ∈ window) (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 8)
    (b z : ℝ) (hs : |s| ≤ 1) : |heat j t b s z| ≤ 7500 := by
  refine (heat_small (window_pos ht).le ht.2 j hj hj' b s z hs).trans ?_
  unfold gdCap; split_ifs <;> norm_num

lemma abs_segment (hs : s ∈ Set.Icc (0:ℝ) 1) : |s| ≤ 1 := by
  rw [abs_of_nonneg hs.1]; exact hs.2

lemma mix_close (ht : t ∈ window) (ha : ∑ i, a i^2 = 1)
    (j : ℕ) (hj : j ≤ 5) (x : Cube n) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    |mix j t 0 a x s - mix j t 0 a x 0| ≤ 75000 * √(mass4 a) := by
  have h₁ : t^2 < 1 := by linarith [(window_sq ht).2]
  refine mvt_unit (g := mixD j t 0 a x) (fun _ h => mix_deriv _ _ _ _ h₁ (abs_segment h))
    (fun z hz => ?_) hs
  let b := t^2 * lin a x - 0
  rw [show (75000:ℝ) = 10 * 7500 by norm_num]
  exact resample_sum_short (abs_window ht) (abs_segment hz) (by norm_num : (0:ℝ) ≤ 7500)
    (heat_spatial (j+1) t b z) (heat_spatial (j+2) t b z)
    (fun y => heat8 ht (j+3) (by omega) (by omega) b y (abs_segment hz)) a ha x

lemma mix_point (ht : t ∈ window) (ha : ∑ i, a i^2 = 1)
    (j : ℕ) (hj : j ≤ 2) (x : Cube n) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    |mixD j t 0 a x s + (s^2 * (t * (1-t^2))) *
      (Z a x * mix (j+3) t 0 a x 0)| ≤ 132000 * mass4 a := by
  let b := t^2 * lin a x - 0
  have hmax (i) : |a i| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]
    exact (sq_le_dot a i).trans_eq ((dot_self_eq _).trans ha)
  have he : |mixD j t 0 a x s + s^2 * (t * (1-t^2) * Z a x) * mix (j+3) t 0 a x s +
        s^3 * ((1-t^2) * (1-3*t^2) * mass4 a / 3) * mix (j+4) t 0 a x s| ≤
      46 * 1200 * (1 * mass4 a) :=
    resample_sum_long (abs_window ht) (abs_segment hs) (by norm_num : (0:ℝ) ≤ 1200)
      (heat_spatial (j+1) t b s) (heat_spatial (j+2) t b s) (heat_spatial (j+3) t b s)
      (heat_spatial (j+4) t b s) (fun y => heat7 ht (j+5) (by omega) (by omega) b y
      (abs_segment hs)) a ha hmax x
  obtain ⟨h₁,h₂⟩ := tilt_bounds (abs_window ht)
  have hm := mass4_nonneg a
  have hs' := abs_segment hs
  have h₃ : |mix (j+4) t 0 a x s| ≤ 1200 := T_abs_bound (abs_window ht)
    (fun y => heat7 ht (j+4) (by omega) (by omega) b _ hs') x
  have h₄ : |s^3 * ((1-t^2) * (1-3*t^2) * mass4 a / 3) * mix (j+4) t 0 a x s| ≤
      800 * mass4 a := by
    rw [abs_mul,abs_mul,abs_div,abs_mul,abs_mul,abs_of_nonneg hm,abs_pow,
      abs_of_pos (by norm_num : (0:ℝ) < 3)]
    calc
      _ ≤ 1^3 * (1 * 2 * mass4 a / 3) * 1200 := by gcongr
      _ = _ := by ring
  have h₅ : |s^2 * (t * (1-t^2) * Z a x) *
      (mix (j+3) t 0 a x s - mix (j+3) t 0 a x 0)| ≤ 75000 * mass4 a := by
    have ht' := abs_window ht
    have hz := Z_small ha x
    have h₆ := mix_close ht ha (j+3) (by omega) x hs
    rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_pow]
    calc
      _ ≤ 1^2 * (1 * 1 * √(mass4 a)) * (75000 * √(mass4 a)) := by gcongr
      _ = _ := by linear_combination 75000 * sq_sqrt hm
  rw [abs_le] at he h₄ h₅ ⊢
  constructor <;> linarith only [he,h₄,h₅,hm]

lemma mix_skew (ht : t ∈ window) (ha : ∑ i, a i^2 = 1)
    (j : ℕ) (hj : j ≤ 5) :
    |Ex (fun x => sgn a x * Z a x * mix j t 0 a x 0)| ≤ 224000 * mass4 a := by
  have ht0 := window_pos ht
  have ht1 := (window_sq ht).2.trans (by norm_num : (3:ℝ)/5 ≤ 3/4)
  have hd : (1:ℝ)/8 ≤ t^j := by
    have ht2 : t ≤ 1 := by linarith [ht.2]
    exact le_trans (by norm_num : (1:ℝ)/8 ≤ (2/3:ℝ)^5)
      ((pow_le_pow_left₀ (by norm_num) ht.1 5).trans (pow_le_pow_of_le_one ht0.le ht2 hj))
  have he := Z_test (jet_d (t^2) j) (jet7 (sq_nonneg _) ht1 (j+1) (by omega)) ha
  have h₀ := jet5 (sq_nonneg _) ht1 j hj 0
  have hm := mass4_nonneg a
  simp only [mix_zero_deriv j ht0,← mul_div_assoc,Ex_div,abs_div,abs_of_pos (pow_pos ht0 j)]
  rw [div_le_iff₀ (pow_pos ht0 j)]
  refine he.trans ?_
  linarith only [mul_le_mul_of_nonneg_right hd hm,mul_le_mul_of_nonneg_right h₀ hm]

lemma mix_signed (ht : t ∈ window) (ha : ∑ i, a i^2 = 1)
    (j : ℕ) (hj : j ≤ 2) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    |Ex (fun x => sgn a x * mixD j t 0 a x s)| ≤ 360000 * mass4 a := by
  let c := s^2 * (t * (1-t^2))
  have h : |c| ≤ 1 := by
    have h₁ := (tilt_bounds (abs_window ht)).1
    have h₂ := abs_segment hs
    have h₃ := abs_window ht
    unfold c; rw [abs_mul,abs_pow,abs_mul]
    exact (show _ ≤ (1:ℝ)^2 * (1 * 1) by gcongr).trans (by norm_num)
  have he := Ex_abs_bound (fun x => (sign_prod_le (lin a x) _).trans (mix_point ht ha j hj x hs))
  have eq (x : Cube n) : Real.sign (lin a x) * (mixD j t 0 a x s +
      c * (Z a x * mix (j+3) t 0 a x 0)) =
      sgn a x * mixD j t 0 a x s + c * (sgn a x * Z a x * mix (j+3) t 0 a x 0) := by
    unfold sgn; ring
  rw [Ex_congr eq,Ex_add,Ex_mul_left] at he
  have hh : |c * Ex (fun x => sgn a x * Z a x * mix (j+3) t 0 a x 0)| ≤
      224000 * mass4 a := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) h).trans (mix_skew ht ha _ (by omega))
  rw [abs_le] at he hh ⊢
  constructor <;> linarith only [he,hh,mass4_nonneg a]

lemma mix_at_one (t : ℝ) (j : ℕ) (a : Fin n → ℝ) (x : Cube n) :
    mix j t 0 a x 1 = T t (fun y => jet t j (lin a y)) x := by
  unfold mix
  congr 2
  funext y
  simp only [heat,jet,H_spatial,W₀,heatDen,one_pow,sub_self,mul_zero,add_zero,one_mul]
  congr 2; ring

theorem transfer (ht : t ∈ window) (ha : ∑ i, a i^2 = 1)
    (j : ℕ) (hj : j ≤ 2) :
    |Ex (fun x => sgn a x * T t (fun y => jet t j (lin a y)) x) -
      Ex (fun x => sgn a x * jet (t^2) j (lin a x)) / t^j| ≤ 360000 * mass4 a := by
  have h₁ : t^2 < 1 := by linarith [(window_sq ht).2]
  have he := mvt_unit (f := fun s => Ex fun x => sgn a x * mix j t 0 a x s)
    (g := fun s => Ex fun x => sgn a x * mixD j t 0 a x s)
    (fun _ h => Ex_deriv (F := fun s x => sgn a x * mix j t 0 a x s)
      (fun x => (mix_deriv _ _ _ _ h₁ (abs_segment h)).const_mul _))
    (fun _ => mix_signed ht ha j hj) (s := 1) (by simp)
  simpa only [mix_at_one,mix_zero_deriv j (window_pos ht),← mul_div_assoc,Ex_div] using he

end Near
