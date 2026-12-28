import Every.Influence

/-! Arbitrary distinguished coordinates and both endpoints. -/
noncomputable section
namespace Regular.Noise.Every
open Real Finset
variable {n : ℕ}

def vote (a : Fin n → ℝ) (x : Cube n) := Real.sign (lin a x)

def rearrange (e : Equiv.Perm (Fin n)) : Equiv.Perm (Cube n) where
  toFun x := x ∘ e
  invFun x := x ∘ e.symm
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

lemma lin_perm (e : Equiv.Perm (Fin n)) (a : Fin n → ℝ) (x : Cube n) :
    lin (a ∘ e) (rearrange e x) = lin a x := Equiv.sum_comp e (fun i => a i * sg (x i))

lemma strict_perm (e : Equiv.Perm (Fin n)) (a : Fin n → ℝ) (ha : ∀ x, lin a x ≠ 0) :
    ∀ x, lin (a ∘ e) x ≠ 0 := by
  intro x
  obtain ⟨y,rfl⟩ := (rearrange e).surjective x
  rw [lin_perm]; exact ha _

lemma stab_perm (e : Equiv.Perm (Fin n)) (a : Fin n → ℝ) (r : ℝ) :
    stab r (vote (a ∘ e)) = stab r (vote a) := by
  have hk (x y : Cube n) : kernel r (rearrange e x) (rearrange e y) = kernel r x y :=
    Equiv.prod_comp e (fun i => 1+r*sg (x i)*sg (y i))
  rw [stab_eq_kernel,stab_eq_kernel,← Ex_equiv (rearrange e)]
  refine Ex_congr fun x => ?_
  rw [← Ex_equiv (rearrange e)]
  simp only [vote,lin_perm,hk]

lemma endpoints (a : Fin n → ℝ) (ha : ∀ x, lin a x ≠ 0)
    (h : ∀ r : ℝ, 0 < r → r < 1 → G r < stab r (vote a))
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) : G r ≤ stab r (vote a) := by
  rcases hr.eq_or_lt with he|he
  · subst r; simp only [G,arcsin_zero,mul_zero,stab]
    exact sum_nonneg fun _ _ => by positivity
  rcases hr'.eq_or_lt with hu|hu
  · subst r
    have hg : G 1 = 1 := by rw [G,arcsin_one]; field_simp
    rw [hg,stab_eq_kernel]
    change 1 ≤ Ex (fun x => vote a x * T 1 (vote a) x)
    rw [← Ex_const (n := n) (r := 1)]
    refine Ex_mono fun x => ?_
    rw [Ex_const,T_one, vote]
    rcases lt_or_gt_of_ne (ha x) with h|h
    · norm_num [sign_of_neg h]
    · norm_num [sign_of_pos h]
  exact (h r he hu).le

end Regular.Noise.Every
