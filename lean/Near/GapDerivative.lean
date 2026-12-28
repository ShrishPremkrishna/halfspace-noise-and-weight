import Near.Pairing

/-! A differential inequality for the actual gap. -/
noncomputable section
namespace Near
open Real Regular Regular.Noise
variable {n : ℕ} {a : Fin n → ℝ} {t : ℝ}

lemma energy_split (a : Fin n → ℝ) (t : ℝ) :
    energy (T t (sgn a)) = energy (err a t) +
      2 * Ex (fun x => err a t x * force a t x) +
      Ex (fun x => smooth a t x * force a t x) +
      2 * Ex (fun x => T t (sgn a) x * J t (lin a x)) -
      Ex (fun x => smooth a t x * J t (lin a x)) := by
  let u := T t (sgn a)
  let g := smooth a t
  have he (x) : N (err a t) x = N u x - N g x := N_sub u g x
  have hx : Ex (fun x => g x * N u x) = Ex (fun x => u x * N g x) := by
    rw [N_adj]
    exact Ex_congr fun x => mul_comm _ _
  have hh (x) : u x * N u x =
      err a t x * N (err a t) x + 2 * (err a t x * force a t x) +
      g x * force a t x + 2 * (u x * J t (lin a x)) - g x * J t (lin a x) +
      g x * N u x - u x * N g x := by
    rw [he,force,err]; unfold u g; ring
  unfold energy
  rw [Ex_congr hh,Ex_sub,Ex_add,hx,add_sub_cancel_right,Ex_sub,Ex_add,Ex_add,Ex_add,
    Ex_mul_left,Ex_mul_left]

def gapPrime (a : Fin n → ℝ) (t : ℝ) :=
  2/t * (energy (T t (sgn a)) - t^2 * DG (t^2))

lemma gap_deriv (ht : t ∈ window) (a : Fin n → ℝ) :
    HasDerivAt (gapCurve a) (gapPrime a t) t := by
  have hd := window_pos ht
  have he := norm_deriv (F := fun u => T u (sgn a))
    (G := fun x => N (T t (sgn a)) x / t) (T_flow hd (sgn a))
  obtain ⟨hl,hh⟩ := window_sq ht
  have hg := (G_deriv hl hh).comp t (hasDerivAt_pow 2 t)
  simp only [← mul_div_assoc,Ex_div] at he
  unfold gapCurve
  simp only [stab_sq]
  refine (he.sub hg).congr_deriv ?_
  rw [gapPrime,energy]; norm_num; field_simp

lemma energy_close (ht : t ∈ window) (ht' : t ≤ 18/25) (ha : ∑ i, a i^2 = 1)
    (hb : 1/10^172 ≤ mass4 a) :
    |energy (T t (sgn a)) - t^2 * DG (t^2)| ≤
      10002 * gapCurve a t + 22000000000 * mass4 a := by
  have hm := mass4_nonneg a
  have h₁ := err_energy ha hb ht ht'
  have h₂ : 0 ≤ energy (err a t) := N_positive _
  have h₃ := abs_le.mp (force_cross hm (force_size ht ha) (err a t))
  have h₄ := abs_le.mp (force_mean ht ha)
  have h₅ := abs_le.mp (mixed_J ht ha)
  have h₆ := abs_le.mp (smooth_J ht ha)
  rw [energy_split,abs_le]
  constructor <;> linarith only [hm,h₁,h₂,h₃,h₄,h₅,h₆,size_bound ht ha]

/-- For nonregular inputs the derivative loss is allowed to depend
linearly on the gap itself. The parameter t is the square root of r. -/
theorem gap_deriv_bound (ht : t ∈ window) (ht' : t ≤ 18/25)
    (ha : ∑ i, a i^2 = 1) (hb : 1/10^172 ≤ mass4 a) :
    |gapPrime a t| ≤ 30006 * gapCurve a t + 66000000000 * mass4 a := by
  rw [gapPrime,abs_mul,abs_of_pos (div_pos two_pos (window_pos ht))]
  have h : 2/t ≤ 3 := (div_le_iff₀ (window_pos ht)).mpr (by linarith [ht.1])
  refine (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans ?_
  linarith only [energy_close ht ht' ha hb]

#print axioms gap_deriv_bound

end Near
