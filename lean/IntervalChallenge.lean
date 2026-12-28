import Mathlib

/-! The two claims, stated using only finite sums and the real arcsine. -/
namespace IntervalChallenge
open Finset Real
noncomputable section

def stability {n : ℕ} (r : ℝ) (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ A : Finset (Fin n), r ^ A.card *
    ((∑ x : Fin n → Bool, f x * ∏ i ∈ A, (if x i then (1:ℝ) else -1)) / 2^n)^2

def surplus (c : ℝ) : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ) (b : ℝ), (∑ i, a i ^ 2) = 1 → b = 1 ∨ b = -1 →
    let f := fun x : Fin n → Bool =>
      let z := ∑ i, a i * (if x i then (1:ℝ) else -1)
      if z = 0 then b else Real.sign z
    1/3 + c * (∑ i, a i ^ 4) ≤ stability (1/2) f

def affine (radius : ℝ) : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ) (s b r : ℝ), b = 1 ∨ b = -1 → |r - 1/2| ≤ radius →
    let f := fun x : Fin n → Bool =>
      let z := ∑ i, a i * (if x i then (1:ℝ) else -1)
      if z = s then b else Real.sign (z - s)
    2 / π * arcsin r < stability r f

end
end IntervalChallenge
