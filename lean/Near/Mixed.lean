import Near.Moment

/-! Extract the ordered pairs of mixed slots from the Gram residual. -/
noncomputable section
namespace Near
open Third Finset
variable {n : ℕ}

def key (i j : Fin n) : Vec n (Fin 3) :=
  fun k => if k = i then 2 else if k = j then 1 else 0

def v (z : Fin 3) : ℝ := if z = 0 then -1/3 else 1

def mixed (a : Fin n → ℝ) (i j : Fin n) :=
  avg P fun t => v (t i) * Third.val (t j) * sparse a t

lemma key_Z (a : Fin n → ℝ) {i j : Fin n} (h : j ≠ i) :
    coord Z (sparse a) (key i j) = mixed a i j := by
  refine sum_congr rfl fun t _ => ?_
  have e (k : Fin n) : Z (t k) (key i j k) =
      P (t k) * (if k = i then v (t k) else 1) * (if k = j then Third.val (t k) else 1) := by
    by_cases hi : k = i
    · subst k; generalize t i = z; fin_cases z <;> norm_num [key,Z,v,P,h.symm]
    by_cases hj : k = j
    · subst k; generalize t j = z; fin_cases z <;> norm_num [key,Z,v,P,h,Third.val]
    · simp [key,hi,hj,Z,P]
  simp only [e, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true]
  ring

lemma key_X (f : Vec n Bool → ℝ) (i j : Fin n) : coord X f (key i j) = 0 := by
  refine sum_eq_zero fun x _ => ?_
  rw [prod_eq_zero (mem_univ i) (by simp [key,X] : X (x i) (key i j i) = 0), zero_mul]

lemma key_w {i j : Fin n} (h : j ≠ i) : ∏ k, w (key i j k) = 2 := by
  rw [prod_eq_single j]
  · simp [key,h,w]
  · intro k _ hk
    by_cases hi : k = i <;> simp [key,hi,hk,w]
  · simp

lemma key_inj :
    Set.InjOn (fun p : Σ _ : Fin n, Fin n => key p.1 p.2)
      ↑(univ.sigma (tailSet (n := n))) := by
  rintro ⟨i,j⟩ h ⟨k,l⟩ _ e
  change key i j = key k l at e
  have hj : j ≠ i := (mem_erase.mp (mem_sigma.mp h).2).1
  have ei := congrFun e i
  have ek : i = k := by
    by_contra hn
    by_cases hl : i = l <;> norm_num [key,hn,hl] at ei
    grind
  subst k
  have ej := congrFun e j
  have el : j = l := by
    by_contra hn
    norm_num [key,hj,hn] at ej
  subst l; rfl

theorem extract (a : Fin n → ℝ) (f : Vec n Bool → ℝ) :
    2 * (∑ i, ∑ j ∈ tailSet i, mixed a i j ^ 2) ≤ residual w X Z f (sparse a) := by
  rw [sum_sigma', mul_sum, Third.residual, avg]
  refine sum_le_sum_of_injOn _ key_inj (subset_univ _) ?_ ?_
  · rintro ⟨i,j⟩ hj
    have h : j ≠ i := (mem_erase.mp (mem_sigma.mp hj).2).1
    simp only [key_X, key_Z a h, key_w h, zero_sub, neg_sq, le_refl]
  · exact fun _ _ _ => mul_nonneg (prod_nonneg fun _ _ => w_nonneg _) (sq_nonneg _)

lemma sign_upper (u : ℝ) : Real.sign u ≤ 1 := by
  rcases lt_trichotomy u 0 with h|h|h
  · norm_num [Real.sign_of_neg h]
  · simp [h]
  · simp [Real.sign_of_pos h]

lemma sign_nonpos {u : ℝ} (h : u ≤ 0) : Real.sign u ≤ 0 := by
  rcases h.eq_or_lt with h|h
  · simp [h]
  · norm_num [Real.sign_of_neg h]

lemma pair_pos (c t : ℝ) (h : 0 < t) :
    truncAbs |c| t ≤ t * (2 * Real.sign t - Real.sign (c+t) - Real.sign (-c+t)) := by
  rw [Real.sign_of_pos h]
  unfold truncAbs
  rw [abs_of_pos h]
  split
  · rename_i he
    have hl : Real.sign (c+t) + Real.sign (-c+t) ≤ 1 := by
      rcases le_total c 0 with hc|hc
      · rw [abs_of_nonpos hc] at he
        linarith [sign_nonpos (show c+t ≤ 0 by linarith), sign_upper (-c+t)]
      · rw [abs_of_nonneg hc] at he
        linarith [sign_nonpos (show -c+t ≤ 0 by linarith), sign_upper (c+t)]
    nlinarith
  · exact mul_nonneg h.le (by linarith [sign_upper (c+t), sign_upper (-c+t)])

lemma pair_all (c t : ℝ) :
    truncAbs |c| t ≤ t * (2 * Real.sign t - Real.sign (c+t) - Real.sign (-c+t)) := by
  rcases lt_trichotomy t 0 with h|h|h
  · have he := pair_pos (-c) (-t) (neg_pos.mpr h)
    rw [abs_neg, ← neg_add, show - -c + -t = -(-c+t) by ring,
      Real.sign_neg, Real.sign_neg, Real.sign_neg] at he
    unfold truncAbs at he ⊢
    rw [abs_neg] at he
    linarith
  · simp [h,truncAbs]
  · exact pair_pos c t h

theorem project (a : Fin n → ℝ) (i : Fin n) :
    moment a i ≤ -8 * ∑ j ∈ tailSet i, a j * mixed a i j := by
  have eq : (∑ j ∈ tailSet i, a j * mixed a i j) =
      avg P (fun t => v (t i) * R a (tailSet i) t * sparse a t) := by
    unfold mixed
    simp_rw [← scale]
    rw [← avsum P _ (fun j t => a j * (v (t i) * Third.val (t j) * sparse a t))]
    refine avcongr fun t => ?_
    rw [R, mul_sum, sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  rw [eq, replace P Psum i, ← scale]
  apply avg_mono Pnn
  intro t
  have ht : i ∉ tailSet i := notMem_erase i _
  have h (z : Fin 3) : sparse a (Function.update t i z) =
      Real.sign (a i * Third.val z + R a (tailSet i) t) := by
    change Real.sign (R a univ _) = _
    have hi : insert i (tailSet i) = univ := insert_erase (mem_univ i)
    exact congrArg Real.sign (hi ▸ R_insert a (tailSet i) i ht t z)
  simp only [P_expand, Function.update_self, R_update a _ i ht, h]
  norm_num [Third.val,v]
  linarith only [pair_all (a i) (R a (tailSet i) t)]

theorem mixed_row {a : Fin n → ℝ} (ha : mass a univ = 1) (i : Fin n) (hi : good a i) :
    a i ^ 4 / 17179869184 ≤ ∑ j ∈ tailSet i, mixed a i j ^ 2 := by
  have h := (moment_lb ha i hi).trans (project a i)
  have hq := pow_le_pow_left₀ (by positivity) h 2
  have hc : (∑ j ∈ tailSet i, a j * mixed a i j)^2 ≤ ∑ j ∈ tailSet i, mixed a i j ^ 2 := by
    refine (sum_mul_sq_le_sq_mul_sq (tailSet i) a (mixed a i)).trans ?_
    exact mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _) (mass_le ha _)
  linarith only [hq,hc]

end Near
