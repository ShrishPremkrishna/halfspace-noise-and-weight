import Near.Law

/-! A block with a visible sparse contribution. -/
noncomputable section
namespace Near
open Third Finset
variable {n : ℕ}

def mass (a : Fin n → ℝ) (s : Finset (Fin n)) := ∑ j ∈ s, a j ^ 2

lemma mass_nn (a : Fin n → ℝ) (s : Finset (Fin n)) : 0 ≤ mass a s :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma mass_mono (a : Fin n → ℝ) {s t : Finset (Fin n)} (h : s ⊆ t) :
    mass a s ≤ mass a t :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => sq_nonneg _

lemma mass_le {a : Fin n → ℝ} (ha : mass a univ = 1) (s : Finset (Fin n)) :
    mass a s ≤ 1 := (mass_mono a (subset_univ s)).trans_eq ha

lemma P_expand (F : Fin 3 → ℝ) :
    (∑ z, P z * F z) = 3/4 * F 0 + (1/8 * F 1 + 1/8 * F 2) := by
  norm_num [Fin.sum_univ_succ, P]

theorem moments (a : Fin n → ℝ) (s : Finset (Fin n)) :
    avg P (fun x => R a s x ^ 2) = mass a s / 4 ∧
    avg P (fun x => R a s x ^ 4) ≤ mass a s ^ 2 / 4 := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [R, mass, sum_empty, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, avg_const P Psum, zero_div, le_refl, and_self]
  | @insert i s hi ih =>
    have e : mass a (insert i s) = a i ^ 2 + mass a s := sum_insert hi
    have h₂ : avg P (fun x => R a (insert i s) x ^ 2) =
        avg P (fun x => R a s x ^ 2 + a i ^ 2 / 4) := by
      rw [replace P Psum i]
      refine avcongr fun x => ?_
      simp only [P_expand, R_insert a s i hi]
      norm_num [Third.val]; ring
    have h₄ : avg P (fun x => R a (insert i s) x ^ 4) =
        avg P (fun x => R a s x ^ 4 + (3/2 * a i ^ 2) * R a s x ^ 2 + a i ^ 4 / 4) := by
      rw [replace P Psum i]
      refine avcongr fun x => ?_
      simp only [P_expand, R_insert a s i hi]
      norm_num [Third.val]; ring
    rw [h₂, h₄, avg_add, avg_add, avg_add, scale, avg_const P Psum, avg_const P Psum,
      ih.1, e]
    constructor
    · ring
    · linarith only [ih.2, mul_nonneg (sq_nonneg (a i)) (mass_nn a s)]

def band (d u : ℝ) : ℝ := if d/8 ≤ |u| ∧ |u| ≤ d then 1 else 0

lemma band_minor {d : ℝ} (hd : 0 < d) (u : ℝ) :
    d^2 * u^2 - u^4 - d^4/64 ≤ d^4 / 4 * band d u := by
  have hs : 0 ≤ d^4 := by positivity
  unfold band
  split
  · nlinarith only [hs, sq_nonneg (d^2-2*u^2), mul_nonneg (sq_nonneg d) (sq_nonneg u)]
  · rename_i h
    rw [mul_zero]
    rcases lt_or_ge |u| (d/8) with hl|hl
    · have he : |u|^2 ≤ (d/8)^2 := by gcongr
      rw [sq_abs] at he
      linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg d), show 0 ≤ u^4 by positivity]
    · have he : d ≤ |u| := (lt_of_not_ge (fun hh => h ⟨hl,hh⟩)).le
      have hq : d^2 ≤ |u|^2 := by gcongr
      rw [sq_abs] at hq
      linarith only [mul_le_mul_of_nonneg_right hq (sq_nonneg u), hs]

lemma small_block {d : ℝ} (hd : 0 < d) (a : Fin n → ℝ) (s : Finset (Fin n))
    (hl : d^2 / 4 ≤ mass a s) (hu : mass a s ≤ d^2 / 2) :
    1/8 ≤ avg P (fun x => band d (R a s x)) := by
  have h := avg_mono Pnn (fun x => band_minor hd (R a s x))
  rw [avg_sub, avg_sub, scale, scale, avg_const P Psum, (moments a s).1] at h
  apply le_of_mul_le_mul_left _ (show 0 < d^4 / 4 by positivity)
  linarith only [h, (moments a s).2, mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl),
    mul_le_mul_of_nonneg_left hl (sq_nonneg d), show 0 ≤ d^4 by positivity]

lemma large_block {d : ℝ} (hd : 0 < d) (a : Fin n → ℝ) (i : Fin n)
    (hl : d/2 ≤ |a i|) (hu : |a i| ≤ d) :
    1/8 ≤ avg P (fun x => band d (R a {i} x)) := by
  simp only [R, sum_singleton]
  rw [one_coord P Psum i (fun z => band d (a i * Third.val z)), P_expand]
  have h₁ : d/8 ≤ |a i| := by linarith
  have h₀ : ¬ d/8 ≤ 0 := by linarith
  norm_num [band, Third.val, h₀, h₁, hu]

lemma first_crossing (a : Fin n → ℝ) (s : Finset (Fin n)) (c : ℝ) (hc : 0 < c)
    (hl : c ≤ mass a s) (hu : ∀ i ∈ s, a i ^ 2 ≤ c) :
    ∃ u ⊆ s, c ≤ mass a u ∧ mass a u ≤ 2*c := by
  induction s using Finset.induction_on with
  | empty => simp [mass] at hl; linarith
  | @insert i s hi ih =>
    by_cases h : c ≤ mass a s
    · obtain ⟨u, hs, h₁, h₂⟩ := ih h (fun j hj => hu j (mem_insert_of_mem hj))
      exact ⟨u, hs.trans (subset_insert i s), h₁, h₂⟩
    · refine ⟨_, Subset.rfl, hl, ?_⟩
      rw [show mass a (insert i s) = a i ^ 2 + mass a s by exact sum_insert hi]
      linarith [hu i (mem_insert_self i s)]

theorem choose_block {d : ℝ} (hd : 0 < d) (a : Fin n → ℝ) (s : Finset (Fin n))
    (hl : d^2/4 ≤ mass a s) (hu : ∀ i ∈ s, |a i| ≤ d) :
    ∃ u ⊆ s, 1/8 ≤ avg P (fun x => band d (R a u x)) := by
  by_cases h : ∃ i ∈ s, d/2 ≤ |a i|
  · obtain ⟨i,hi,hv⟩ := h
    exact ⟨{i}, singleton_subset_iff.mpr hi, large_block hd a i hv (hu i hi)⟩
  have hv (i) (hi : i ∈ s) : a i ^ 2 ≤ d^2/4 := by
    have hh : |a i| ≤ d/2 := (lt_of_not_ge fun hn => h ⟨i,hi,hn⟩).le
    have he : |a i|^2 ≤ (d/2)^2 := by gcongr
    rw [sq_abs] at he
    linarith
  obtain ⟨u,hs,h₁,h₂⟩ := first_crossing a s _ (by positivity) hl hv
  exact ⟨u,hs,small_block hd a u h₁ (by linarith)⟩

end Near
