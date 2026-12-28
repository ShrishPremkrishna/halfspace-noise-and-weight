import Near.Block

/-! A finite collision estimate for the complementary block. -/
noncomputable section
namespace Near
open Third Finset
variable {n : ℕ}

def coin (x : Bool) : ℝ := if x then (2 + Real.sqrt 2)/4 else (2 - Real.sqrt 2)/4

lemma coin_sum : ∑ x, coin x = 1 := by simp [coin]; ring
lemma coin_nn (x) : 0 ≤ coin x := by
  have h : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  cases x <;> simp only [coin, Bool.false_eq_true, ↓reduceIte] <;>
    linarith [Real.sqrt_nonneg 2]

def Y (a : Fin n → ℝ) (s : Finset (Fin n)) (x : Vec n Bool) :=
  ∑ i ∈ s, a i * (bit (x i) / 2)

theorem difference (a : Fin n → ℝ) (s : Finset (Fin n)) (F : ℝ → ℝ) :
    avg coin (fun x => avg coin (fun y => F (Y a s x - Y a s y))) =
      avg P (fun z => F (R a s z)) := by
  have h (i : Fin n) (z : Fin 3) :
      (∑ x : Bool, ∑ y : Bool, if diff (x,y) = z then coin x * coin y else 0) = P z := by
    fin_cases z <;> norm_num [coin, P, diff, Fintype.sum_bool] <;>
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  refine Eq.trans ?_ (push₂ coin coin P (fun _ : Fin n => fun x y => diff (x,y))
    h (fun z => F (R a s z)))
  refine avcongr fun x => avcongr fun y => congrArg F ?_
  rw [Y, Y, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [diff_val]; simp; ring

def close (d u : ℝ) : ℝ := if |u| ≤ d/16 then 1 else 0
def cells (d : ℝ) := range (⌊32/d⌋₊ + 1)
def slot (d u : ℝ) := ⌊(u+1)*16/d⌋₊
def cell (d u : ℝ) (k : ℕ) : ℝ := if |u| ≤ 1 ∧ slot d u = k then 1 else 0

lemma count_cells {d : ℝ} (hd : 0 < d) (hu : d ≤ 1) :
    ((cells d).card : ℝ) * d ≤ 33 := by
  rw [cells, card_range, Nat.cast_add, Nat.cast_one]
  have h := (le_div_iff₀ hd).mp (Nat.floor_le (by positivity : (0:ℝ) ≤ 32/d))
  linarith

lemma cell_cover {d : ℝ} (hd : 0 < d) (u : ℝ) :
    1 - u^2 ≤ ∑ k ∈ cells d, cell d u k := by
  by_cases h : |u| ≤ 1
  · have hx : (u+1)*16/d ≤ 32/d := by
      apply div_le_div_of_nonneg_right _ hd.le; linarith [(abs_le.mp h).2]
    have hk : slot d u ∈ cells d := mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono hx))
    simp only [cell, h, true_and, sum_ite_eq, hk, ite_true]
    linarith [sq_nonneg u]
  · simp only [cell, h, false_and, ite_false, sum_const_zero]
    have he : (1:ℝ)^2 ≤ |u|^2 := by gcongr; exact le_of_not_ge h
    rw [sq_abs] at he; linarith

lemma slot_bounds {d : ℝ} (hd : 0 < d) {u : ℝ} (hu : |u| ≤ 1) :
    (slot d u : ℝ) * d ≤ (u+1)*16 ∧ (u+1)*16 < ((slot d u : ℝ) + 1)*d := by
  have h : 0 ≤ u+1 := by linarith [(abs_le.mp hu).1]
  exact ⟨(le_div_iff₀ hd).mp (Nat.floor_le (by positivity)),
    (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)⟩

lemma cell_pair {d : ℝ} (hd : 0 < d) (u v : ℝ) :
    ∑ k ∈ cells d, cell d u k * cell d v k ≤ close d (u-v) := by
  by_cases hu : |u| ≤ 1
  · simp only [cell, hu, true_and, ite_mul, one_mul, zero_mul, sum_ite_eq]
    split
    · split
      · rename_i h
        have h₁ := slot_bounds hd hu
        have h₂ := slot_bounds hd h.1
        rw [h.2] at h₂
        have hc : |u-v| ≤ d/16 := abs_le.mpr ⟨by linarith, by linarith⟩
        simp [close,hc]
      · unfold close; split <;> norm_num
    · unfold close; split <;> norm_num
  · simp only [cell, hu, false_and, ite_false, zero_mul, sum_const_zero]
    unfold close; split <;> norm_num

theorem collision {d : ℝ} (hd : 0 < d) (hu : d ≤ 1) (a : Fin n → ℝ)
    (ha : mass a univ = 1) (s : Finset (Fin n)) :
    d/64 ≤ avg P (fun z => close d (R a s z)) := by
  obtain ⟨y,hy⟩ : ∃ y, avg coin (fun x => (Y a s y - Y a s x)^2) ≤ 13/50 := by
    by_contra! h
    have he := avg_mono coin_nn fun y => (h y).le
    rw [avg_const coin coin_sum, difference a s (fun u => u^2), (moments a s).1] at he
    linarith [mass_le ha s]
  let L (x) := Y a s x - Y a s y
  let M (k) := avg coin (fun x => cell d (L x) k)
  have h₀ : 37/50 ≤ ∑ k ∈ cells d, M k := by
    have he := avg_mono coin_nn fun x => cell_cover hd (L x)
    rw [avg_sub, avg_const coin coin_sum, avsum coin _ (fun k x => cell d (L x) k)] at he
    have hl : avg coin (fun x => L x ^ 2) ≤ 13/50 := by
      refine le_trans (le_of_eq (avcongr fun x => ?_)) hy
      unfold L; ring
    exact (show 37/50 ≤ 1 - avg coin (fun x => L x ^ 2) by linarith).trans he
  have h₁ : ∑ k ∈ cells d, M k ^ 2 ≤ avg P (fun z => close d (R a s z)) := by
    rw [← difference a s (close d)]
    have he := avg_mono coin_nn fun x => avg_mono coin_nn fun z =>
      cell_pair hd (L x) (L z)
    simp only [L, sub_sub_sub_cancel_right] at he
    simp_rw [avsum coin (cells d) (fun k z => cell d (Y a s _ - Y a s y) k *
      cell d (Y a s z - Y a s y) k), scale] at he
    rw [avsum coin (cells d) (fun k x => cell d (L x) k * M k)] at he
    simpa only [scale', M, sq, L] using he
  have he := sum_mul_sq_le_sq_mul_sq (cells d) (fun _ => (1:ℝ)) M
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at he
  have hs : (37/50:ℝ)^2 ≤ (∑ k ∈ cells d, M k)^2 := by gcongr
  have h₂ := mul_le_mul_of_nonneg_right (hs.trans he) hd.le
  have h₃ := mul_le_mul_of_nonneg_right (count_cells hd hu)
    (show 0 ≤ ∑ k ∈ cells d, M k^2 from sum_nonneg fun _ _ => sq_nonneg _)
  linarith only [h₂,h₃,h₁,hd]

end Near
