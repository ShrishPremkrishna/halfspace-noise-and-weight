import Mathlib

/-! Standalone statements of the results and two boundary tests. -/
noncomputable section
namespace Joint
open Real Finset

def linear {n : ℕ} (a : Fin n → ℝ) (x : Fin n → Bool) :=
  ∑ i, a i * (if x i then (1:ℝ) else -1)

def signAt {n : ℕ} (a : Fin n → ℝ) (s b : ℝ) (x : Fin n → Bool) :=
  if linear a x = s then b else Real.sign (linear a x - s)

def levelOne {n : ℕ} (a : Fin n → ℝ) :=
  ∑ i, ((∑ x : Fin n → Bool, Real.sign (linear a x) * (if x i then (1:ℝ) else -1)) /
    2 ^ n) ^ 2

def stability {n : ℕ} (r : ℝ) (f : (Fin n → Bool) → ℝ) :=
  ∑ A : Finset (Fin n), r ^ A.card *
    ((∑ x : Fin n → Bool, f x * ∏ i ∈ A, (if x i then (1:ℝ) else -1)) / 2^n)^2

def gap (K : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
    ∀ (n : ℕ) (a : Fin n → ℝ), (∑ i, a i^2) = 1 → (∀ x, linear a x ≠ 0) →
    (∃ i, ε ≤ |a i|) → K + c ≤ levelOne a

def fourthGain (K : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (a : Fin n → ℝ), (∑ i, a i^2) = 1 →
    (∀ x, linear a x ≠ 0) → K + c * (∑ i, a i^4) ≤ levelOne a

def nearZero (K : ℝ) : Prop :=
  ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ r : ℝ, 0 < r → r ≤ r₁ →
    ∀ (n : ℕ) (a : Fin n → ℝ) (s b : ℝ), b = 1 ∨ b = -1 → (∑ i, a i^2) = 1 →
    K * arcsin r < stability r (signAt a s b)

def nearHalf (δ : ℝ) : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ) (s b r : ℝ), b = 1 ∨ b = -1 → |r-1/2| ≤ δ →
    (2/π) * arcsin r < stability r (signAt a s b)

def centerGain (c : ℝ) : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ) (b : ℝ), (∑ i, a i^2) = 1 → b = 1 ∨ b = -1 →
    1/3 + c * (∑ i, a i^4) ≤ stability (1/2) (signAt a 0 b)

def strictGain (δ : ℝ) : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ) (r : ℝ), (∑ i, a i^2) = 1 →
    (∀ x, linear a x ≠ 0) → |r-1/2| ≤ δ →
    (2/π) * arcsin r + (∑ i, a i^4) / 10^11 ≤
      stability r (fun x => Real.sign (linear a x))

def wins (r : ℝ) (P : ∀ n : ℕ, (Fin n → ℝ) → Prop) : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ) (s b : ℝ), b = 1 ∨ b = -1 →
    (∑ i, a i^2) = 1 → P n a → (2/π) * arcsin r < stability r (signAt a s b)

def remaining (δ : ℝ) : Prop :=
  ∀ r₁ r₀ d : ℝ,
    (∀ r, 0 < r → r ≤ r₁ → wins r (fun _ _ => True)) →
    (∀ r, r₀ ≤ r → r < 1 → wins r (fun _ _ => True)) →
    (∀ r, 0 < r → r < 1 → wins r (fun _ a => ∀ i, |a i| ≤ d)) →
    ∀ (n : ℕ) (a : Fin n → ℝ) (s b r : ℝ), b = 1 ∨ b = -1 → (∑ i, a i^2) = 1 →
    0 < r → r < 1 → stability r (signAt a s b) ≤ (2/π) * arcsin r →
    r₁ < r ∧ r < r₀ ∧ δ < |r-1/2| ∧ ∃ i, d < |a i|

def allSigns (δ : ℝ) : Prop :=
  ∀ (n : ℕ) (f : (Fin n → Bool) → ℝ), (∀ x, |f x| = 1) →
    ∀ r : ℝ, |r-1/2| ≤ δ → 2 / π * arcsin r < stability r f

def dominant {n : ℕ} (a : Fin n → ℝ) : Prop :=
  (∀ x, linear a x ≠ 0) ∧ ∃ i, 19 * (∑ j, a j^2) ≤ 29 * a i^2

def allCorrelations (K : ℝ) : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ), dominant a → ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
    K * arcsin r ≤ stability r (fun x => Real.sign (linear a x))

def interior (K : ℝ) : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ), dominant a → ∀ r : ℝ, 0 < r → r < 1 →
    K * arcsin r < stability r (fun x => Real.sign (linear a x))

def liftedDominant (K : ℝ) : Prop :=
  ∀ (n : ℕ) (f : (Fin n → Bool) → ℝ) (a : Fin (n+1) → ℝ), dominant a →
    (∀ x : Fin (n+1) → Bool,
      (if x 0 then f (Fin.tail x) else -f (fun i => !(Fin.tail x i))) =
        Real.sign (linear a x)) →
    (∀ r : ℝ, 0 ≤ r → r ≤ 1 → K * arcsin r ≤ stability r f) ∧
    (∀ r : ℝ, 0 < r → r < 1 → K * arcsin r < stability r f)

end Joint
