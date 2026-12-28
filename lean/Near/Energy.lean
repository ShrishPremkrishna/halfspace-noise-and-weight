import Near.Edges

/-! Energy of an error transported by the cube noise operator. -/
noncomputable section
namespace Near
open Real Regular Regular.Noise
variable {n : ℕ}

def size (B : ℝ) (e : Cube n → ℝ) := Ex (fun x => e x ^ 2) + 10000 * B
def energy (e : Cube n → ℝ) := Ex (fun x => e x * N e x)

lemma force_bound {B : ℝ} (hB : 0 ≤ B) {V : Cube n → ℝ}
    (hV : ∀ x, |V x| ≤ 100 * √B) (x : Cube n) : V x ^ 2 ≤ 10000 * B := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (hV x) 2
  rw [sq_abs,mul_pow,sq_sqrt hB] at h
  linarith only [h]

lemma force_cross {B : ℝ} (hB : 0 ≤ B) {V : Cube n → ℝ}
    (hV : ∀ x, |V x| ≤ 100 * √B) (e : Cube n → ℝ) :
    |Ex (fun x => e x * V x)| ≤ size B e := by
  have h := Ex_mono fun x => show |e x * V x| ≤ e x ^ 2 + 10000*B by
    rw [abs_le]
    constructor <;> nlinarith only [force_bound hB hV x,hB,sq_nonneg (e x),
      sq_nonneg (e x + V x),sq_nonneg (e x - V x)]
  rw [Ex_add,Ex_const] at h
  exact (abs_Ex_le _).trans h

lemma quotient_ineq {B : ℝ} (hB : 0 < B) {V : Cube n → ℝ}
    (hV : ∀ x, |V x| ≤ 100 * √B) (e : Cube n → ℝ) :
    -size B e ≤ 2 * Ex (fun x => N e x * (N e x + V x)) -
      (energy e / size B e) * (2 * Ex fun x => e x * (N e x + V x)) := by
  let q := energy e / size B e
  have he := Ex_nonneg (fun x => sq_nonneg (e x))
  have hp : 0 < size B e := by unfold size; positivity
  have eq : q * size B e = energy e := div_mul_cancel₀ _ hp.ne'
  have h := Ex_mono (fun x => show -(10000*B) ≤
      2 * (N e x * (N e x + V x)) - q * (2 * (e x * (N e x + V x))) -
      (2*q) * (e x * N e x) + (2*q^2) * e x^2 by
        linarith only [sq_nonneg (N e x - q * e x), sq_nonneg (N e x - q * e x + V x),
          force_bound hB.le hV x])
  rw [Ex_const,Ex_add,Ex_sub,Ex_sub,Ex_mul_left,Ex_mul_left,Ex_mul_left,
    Ex_mul_left,Ex_mul_left] at h
  change -size B e ≤ _ - q * _
  unfold energy size at eq
  unfold size
  linarith only [h,he,congrArg (q * ·) eq,mul_nonneg (sq_nonneg q) hB.le]

theorem energy_bound {B : ℝ} (hB : 1/10^172 ≤ B) (hB' : B ≤ 1)
    (e V : ℝ → Cube n → ℝ)
    (hd : ∀ t ∈ window, ∀ x, HasDerivAt (fun u => e u x) ((N (e t) x + V t x)/t) t)
    (he : ∀ t ∈ window, ∀ x, |e t x| ≤ 2)
    (hv : ∀ t ∈ window, ∀ x, |V t x| ≤ 100 * √B)
    {s : ℝ} (hs : s ∈ window) (hs' : s ≤ 18/25) :
    energy (e s) ≤ 10000 * size B (e s) := by
  let e' (t : ℝ) (x) := (N (e t) x + V t x) / t
  let E' (t : ℝ) := 2 * Ex fun x => e t x * e' t x
  let A' (t : ℝ) := 2 * Ex fun x => N (e t) x * e' t x
  have hp : 0 < B := lt_of_lt_of_le (by positivity) hB
  have ed (t) (ht : t ∈ window) :
      t * E' t = 2 * Ex fun x => e t x * (N (e t) x + V t x) := by
    simp only [E',e',← mul_div_assoc,Ex_div]
    have := window_pos ht; field_simp
  have ad (t) (ht : t ∈ window) :
      t * A' t = 2 * Ex fun x => N (e t) x * (N (e t) x + V t x) := by
    simp only [A',e',← mul_div_assoc,Ex_div]
    have := window_pos ht; field_simp
  refine frequency_bound (fun t => size B (e t)) (fun t => energy (e t)) E' A'
    (fun t ht => (norm_deriv (F := e) (G := e' t) (hd t ht)).add_const _)
    (fun t ht => energy_deriv (F := e) (G := e' t) (hd t ht)) ?_ ?_ ?_ ?_ hs hs'
  · intro t _
    unfold size
    linarith only [hB, Ex_nonneg fun x => sq_nonneg (e t x)]
  · intro t ht
    have hu := Ex_mono (fun x => pow_le_pow_left₀ (abs_nonneg _) (he t ht x) 2)
    simp only [sq_abs,Ex_const] at hu
    unfold size
    linarith only [hB',hu]
  · intro t ht
    rw [ed t ht, energy]
    simp only [mul_add, Ex_add]
    linarith only [(abs_le.mp (force_cross hp.le (hv t ht) (e t))).1]
  · intro t ht
    rw [mul_sub,ad t ht,mul_left_comm t,ed t ht]
    exact quotient_ineq hp (hv t ht) (e t)

end Near
