import Near.Mixed

/-! The indices with enough smaller neighbors capture a constant share. -/
noncomputable section
namespace Near
open Third Finset
variable {n : ℕ}

def fourth (a : Fin n → ℝ) (s : Finset (Fin n)) := ∑ i ∈ s, a i ^ 4

lemma fourth_nn (a : Fin n → ℝ) (s : Finset (Fin n)) : 0 ≤ fourth a s :=
  sum_nonneg fun _ _ => by positivity

lemma fourth_mono (a : Fin n → ℝ) {s t : Finset (Fin n)} (h : s ⊆ t) :
    fourth a s ≤ fourth a t :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => by positivity

lemma fourth_le {a : Fin n → ℝ} (ha : mass a univ = 1) : fourth a univ ≤ 1 := by
  refine le_trans ?_ ha.le
  exact sum_le_sum fun i _ => by nlinarith [coord_sq ha i, sq_nonneg (a i)]

lemma sq_of_abs {x y : ℝ} (h : |x| ≤ |y|) : x^2 ≤ y^2 := by
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2

theorem good_share {a : Fin n → ℝ} (ha : mass a univ = 1)
    (hb : ∀ i, a i ^ 2 ≤ 4/5) :
    ∃ s : Finset (Fin n), (∀ i ∈ s, good a i) ∧ fourth a univ ≤ 3 * fourth a s := by
  classical
  by_cases h : ∀ i, good a i
  · exact ⟨univ, fun i _ => h i, by linarith [fourth_nn a univ]⟩
  push Not at h
  obtain ⟨j,hj⟩ := h
  let bad := univ.filter (fun i => ¬good a i)
  obtain ⟨i,hi,hmax⟩ := exists_max_image bad (fun k => |a k|)
    ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  have hbad : mass a (smaller a i) < a i ^ 2 / 4 :=
    lt_of_not_ge (mem_filter.mp hi).2
  let s := insert i (smaller a i)
  have hl (k) (hk : k ∈ s) : |a k| ≤ |a i| := by
    rcases mem_insert.mp hk with rfl|hk
    · exact le_rfl
    · exact (mem_filter.mp hk).2
  have hu (k) (hk : k ∈ sᶜ) : |a i| < |a k| := by
    by_contra! hn
    have he := mem_compl.mp hk
    have hki : k ≠ i := fun hh => he (hh.symm ▸ mem_insert_self _ _)
    exact he (mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨hki,mem_univ _⟩,hn⟩))
  have hm : mass a s = a i ^ 2 + mass a (smaller a i) := by
    have hn : i ∉ smaller a i := fun hh => (mem_erase.mp (mem_filter.mp hh).1).1 rfl
    exact sum_insert hn
  have hh : mass a s + mass a sᶜ = 1 := (sum_add_sum_compl s (fun k => a k ^ 2)).trans ha
  have hn : sᶜ.Nonempty := by
    by_contra! hn
    rw [hn, show mass a ∅ = 0 by simp [mass]] at hh
    linarith [hb i]
  obtain ⟨k,hk⟩ := hn
  have hk' : a k^2 ≤ mass a sᶜ := by
    simpa [mass] using mass_mono a (singleton_subset_iff.mpr hk)
  have hi' : a i^2 ≤ 1/2 := by
    linarith [mass_nn a (smaller a i), sq_of_abs (hu k hk).le]
  have hq : fourth a s ≤ a i ^ 2 * mass a s := by
    rw [mass, mul_sum]
    exact sum_le_sum fun k hk => by
      linarith only [mul_le_mul_of_nonneg_right (sq_of_abs (hl k hk)) (sq_nonneg (a k))]
  have hr : a i ^ 2 * mass a sᶜ ≤ fourth a sᶜ := by
    rw [mass, mul_sum]
    exact sum_le_sum fun k hk => by
      linarith only [mul_le_mul_of_nonneg_right (sq_of_abs (hu k hk).le) (sq_nonneg (a k))]
  have hs : mass a s ≤ 2 * mass a sᶜ := by linarith
  have hf : fourth a s + fourth a sᶜ = fourth a univ := sum_add_sum_compl s _
  refine ⟨sᶜ, fun k hk => ?_, ?_⟩
  · by_contra he
    exact (hu k hk).not_ge (hmax k (mem_filter.mpr ⟨mem_univ _,he⟩))
  · linarith only [hq,hr,hf,mul_le_mul_of_nonneg_left hs (sq_nonneg (a i))]

theorem mixed_gain {a : Fin n → ℝ} (ha : mass a univ = 1)
    (hb : ∀ i, a i ^ 2 ≤ 4/5) (f : Vec n Bool → ℝ) :
    fourth a univ / 51539607552 ≤ Third.residual w X Z f (sparse a) / 2 := by
  obtain ⟨s,hg,hs⟩ := good_share ha hb
  have hm : fourth a s / 17179869184 ≤ ∑ i, ∑ j ∈ tailSet i, mixed a i j ^ 2 := by
    rw [fourth, sum_div]
    refine (sum_le_sum fun i hi => mixed_row ha i (hg i hi)).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
      sum_nonneg fun _ _ => sq_nonneg _
  linarith only [extract a f,hm,hs]

end Near
