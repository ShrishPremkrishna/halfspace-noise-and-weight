import Near.Jets

/-! A numerical cutoff and a dimension-free lower bound on the compact range. -/
noncomputable section
namespace Near
open Real Regular Regular.Noise
variable {n : ℕ} {a : Fin n → ℝ} {r : ℝ}

theorem regular_lower (hr : 2/5 ≤ r) (hr' : r ≤ 3/5)
    (ha : ∑ i, a i^2 = 1) (hd : ∀ i, |a i| ≤ 1/10^43) (hs : ∀ x, lin a x ≠ 0) :
    G r + mass4 a / 10^9 ≤ stab r (fun x => Real.sign (lin a x)) := by
  have p : RegularInput a (1/10^43) := ⟨ha,hd,by norm_num,by norm_num⟩
  have hr₀ : 0 < r := by linarith
  have hr₁ : r < 1 := by linarith
  have rt := sqrt_pos.mpr hr₀
  have ht : (√r)^2 ≤ 3/5 := by rwa [sq_sqrt hr₀.le]
  have hj := jets hr₀.le (show r^2 ≤ 3/5 by nlinarith)
  have hj' := jets rt.le ht
  have he : Ex (fun x => |replacementError r 0 (direction a) x|) ≤
      (66 * 10^7) * r * (801 * (1/10^43)) * mass4 (direction a) := by
    simpa only [sq_sqrt hr₀.le] using replacement_mean (by norm_num) rt
      (show (√r)^2 < 1 by linarith) (heat_bound rt.le ht) 0 _ p.unit_u (by positivity) p.max_u
  have hl := square_lower p hj hj' hr₀ hr₁ (by norm_num) he
  have hw : 1/10^8 * mass4 a ≤ 2 * k0 * (√(W a) - k0) := by
    have e := homogeneous_gain p (by norm_num) hs
    rw [← k0_sq] at e
    linarith only [e,sq_sqrt (W_nonneg a)]
  have hm := mass4_nonneg a
  have hu := slope_ge hr₀ hr₁
  have hg := mul_le_mul hu hw (by positivity) (hr₀.le.trans hu)
  have hc : lossConst (10^7) (66 * 10^7) * (1/10^43) ≤ 7/10^9 := by
    norm_num [lossConst]
  have hb := mul_le_mul_of_nonneg_right hc (show 0 ≤ r * mass4 a by positivity)
  linarith only [hl,hg,hb,mul_le_mul_of_nonneg_right hr hm,hm]

#print axioms regular_lower

end Near
