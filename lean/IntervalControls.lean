import IntervalCheck
import Controls

namespace IntervalChallenge
open Real

/-- Extending the stated strict comparison as far as r = 1 is impossible. -/
theorem endpoint : ¬ affine (1/2) := by
  intro h
  let a : Fin 0 → ℝ := fun _ => 0
  have he := h 0 a 0 1 1 (Or.inl rfl) (by norm_num)
  have hg : 2 / π * arcsin 1 = 1 := by rw [arcsin_one]; field_simp
  rw [hg] at he
  let f := Regular.Noise.threshold a 0 1
  have hf : ∀ x, |f x| ≤ 1 := by simp [f, Regular.Noise.threshold, Regular.lin]
  have hb : Regular.Noise.stab 1 f ≤ 1 := by
    simpa only [Regular.Noise.stab,one_pow,one_mul] using Near.coeff_budget hf
  exact (not_lt_of_ge hb) he

/-- Two-bit parity already rules out arbitrary signs at the center. -/
theorem parity : ¬ ∀ (n : ℕ) (f : (Fin n → Bool) → ℝ), (∀ x, |f x| = 1) →
    ∀ r : ℝ, |r-1/2| ≤ 1/10^22 → 2 / π * arcsin r < stability r f := by
  intro h
  apply Third.not_all_boolean
  intro n f hf
  have he := h n f hf (1/2) (by norm_num)
  rw [Third.gaussian] at he
  exact he

#print axioms endpoint
#print axioms parity

end IntervalChallenge
