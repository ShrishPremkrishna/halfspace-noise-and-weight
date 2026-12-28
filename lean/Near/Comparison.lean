import Near.CompactJet

/-! An uncorrected fourth-sum version of the smooth comparison. -/
noncomputable section
namespace Near
open Real Finset Regular Regular.Noise
variable {n : ℕ} {a : Fin n → ℝ} {q : ℝ → ℝ} {L M : ℝ}

lemma mean_bound (ha : ∑ i, a i^2 = 1) : Ex (fun x => |lin a x|) ≤ 1 := by
  have he := Ex_cs (fun x => |lin a x|) (fun _ => 1)
  simp only [mul_one,sq_abs,one_pow,Ex_const,Ex_sq,dot_self_eq,ha] at he
  nlinarith

lemma third_at_zero (h : SteinTest q L M) : |d3 (stein q) 0| ≤ 21*M := by
  have hm := h.hM
  have he := taylor_one h.sol_diff'' (by positivity : 0 ≤ 20*M) h.third_lip 0 1
  rw [sub_zero,abs_one,one_pow,mul_one,one_mul] at he
  unfold d3
  rw [abs_le] at he ⊢
  constructor <;> linarith only [he,hm,abs_le.mp (h.curvature 1),abs_le.mp (h.curvature 0)]

lemma third_mean (h : SteinTest q L M) (ha : ∑ i, a i^2 = 1) :
    |Ex (fun x => d3 (stein q) (lin a x))| ≤ 41*M := by
  have hm := h.hM
  have hi (x) : |d3 (stein q) (lin a x)| ≤ 20*M * |lin a x| + 21*M := by
    have he := h.third_lip (lin a x) 0
    rw [sub_zero] at he
    linarith only [he,third_at_zero h,abs_sub_abs_le_abs_sub (d3 (stein q) (lin a x))
      (d3 (stein q) 0)]
  have he := (abs_Ex_le _).trans (Ex_mono hi)
  rw [Ex_add,Ex_mul_left,Ex_const] at he
  linarith only [he,mul_le_mul_of_nonneg_left (mean_bound ha) hm]

theorem compare_test (h : SteinTest q L M) (ha : ∑ i, a i^2 = 1) :
    |Ex (fun x => q (lin a x)) - Eg q| ≤ 100 * M * mass4 a := by
  have hm := h.hM
  have hb := mass4_nonneg a
  have hu (i) : |a i| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]; exact (sq_le_dot a i).trans_eq ((dot_self_eq _).trans ha)
  let c := Ex (fun x => d3 (stein q) (lin a x))
  have he := sum_stein_edges ha h.hL h.lip c (fun i => 4 * (20 * M) * |a i| ^ 4)
    (fun i => corrected_difference a i h.sol_diff h.sol_diff' h.sol_diff'' (by positivity) h.third_lip)
  have hs : (∑ i, |a i| * (4 * (20*M) * |a i|^4)) ≤ 80*M * mass4 a := by
    unfold mass4
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    refine (mul_le_of_le_one_left (by positivity : 0 ≤ 4 * (20 * M) * |a i| ^ 4) (hu i)).trans_eq ?_
    rw [Even.pow_abs (by decide : Even 4)]; ring
  have ht : |mass4 a / 3 * c| ≤ mass4 a / 3 * (41*M) := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ mass4 a / 3)]
    exact mul_le_mul_of_nonneg_left (third_mean h ha) (by positivity)
  have h₁ := abs_le.mp (he.trans hs)
  change -(80*M * mass4 a) ≤ _ - mass4 a / 3 * c ∧ _ - mass4 a / 3 * c ≤ _ at h₁
  rw [abs_le] at ht ⊢
  constructor <;> linarith only [h₁,ht,mul_nonneg hm hb]

end Near
