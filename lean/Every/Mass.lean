import Every.Sharpen

/-! A complete mass criterion without the separate linear or cubic papers. -/
noncomputable section
namespace Regular.Noise.Every
open Real Finset
variable {n : ℕ}

lemma mass_row (a : Fin n → ℝ) (s : ℝ) (hs : ∀ x, lin a x ≠ s)
    (hm : 1.9*dot a a ≤ s^2) {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    G r < stab r (lift (row a s)) := by
  have ht := ratio_bound a s hs (b := 0.9) (by norm_num) (by linarith) hr.le hr'.le
  rcases lt_or_ge r (1/2) with h|h
  · exact (nineteen_low hr h.le).trans_le ht
  rcases h.eq_or_lt with he|he
  · subst r
    exact (nineteen_low hr le_rfl).trans_le ht
  let q := √((1-r)/2)
  have hp : 0 < q := sqrt_pos.mpr (by linarith)
  have hq : q^2 = (1-r)/2 := sq_sqrt (by linarith)
  have hu : q < 0.5 := by nlinarith
  have eq : 1-2*q^2 = r := by linarith
  rcases le_total (energy (row a s)) (1/2) with hd|hd
  · simpa only [eq] using bias_q a s hs hd hp hu
  rcases le_total q 0.2 with hl|hl
  · simpa only [eq] using nineteen_high a s hs hm hp hl
  · have hb := nineteen_medium hl hu.le hd
    rw [eq] at hb
    exact hb.trans_le ht

theorem mass_head (a : Fin (n+1) → ℝ) (ha : ∀ x, lin a x ≠ 0)
    (hm : 19 * (∑ j, a j ^ 2) ≤ 29 * a 0 ^ 2) {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    G r < stab r (vote a) := by
  have hs : ∀ x, lin (Fin.tail a) x ≠ -a 0 := by
    intro x he
    apply ha (Fin.cons true x)
    rw [lin_cons, show sg true = 1 from rfl, he]
    ring
  rw [← dot_self_eq, dot_succ] at hm
  have h := mass_row (Fin.tail a) (-a 0) hs (by rw [neg_sq]; linarith) hr hr'
  unfold row at h
  rw [lift_sign,neg_neg,Fin.cons_self_tail] at h
  exact h

/-- An arbitrary distinguished coordinate with squared weight at least 19/29. -/
theorem mass_strict (a : Fin n → ℝ) (ha : ∀ x, lin a x ≠ 0)
    (hm : ∃ i, 19 * (∑ j, a j ^ 2) ≤ 29 * a i ^ 2)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1) : G r < stab r (vote a) := by
  obtain ⟨i,hi⟩ := hm
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    let e := Equiv.swap 0 i
    rw [← stab_perm e]
    refine mass_head _ (strict_perm e a ha) ?_ hr hr'
    have h : ∑ j, (a ∘ e) j ^ 2 = ∑ j, a j ^ 2 := Equiv.sum_comp e (fun j => a j ^ 2)
    rw [h, show (a ∘ e) 0 = a i by simp [e]]
    exact hi

theorem mass (a : Fin n → ℝ) (ha : ∀ x, lin a x ≠ 0)
    (hm : ∃ i, 19 * (∑ j, a j ^ 2) ≤ 29 * a i ^ 2)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) : G r ≤ stab r (vote a) :=
  endpoints a ha (fun _ => mass_strict a ha hm) hr hr'

theorem mass_lift (f : Cube n → ℝ) (a : Fin (n+1) → ℝ)
    (hf : lift f = vote a) (ha : ∀ x, lin a x ≠ 0)
    (hi : ∃ i, 19 * (∑ j, a j ^ 2) ≤ 29 * a i ^ 2)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) : G r ≤ stab r f := by
  refine le_trans ?_ (stab_lift_le hr hr' f)
  rw [hf]; exact mass a ha hi hr hr'

#print axioms mass_strict
#print axioms mass
#print axioms mass_lift
end Regular.Noise.Every
