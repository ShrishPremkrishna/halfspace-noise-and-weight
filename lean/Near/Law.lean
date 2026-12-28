import Third.Proof

/-! Finite product laws used for the central surplus. -/
noncomputable section
namespace Near
open Third Finset
variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] {n : ℕ}

lemma scale (p : α → ℝ) (c : ℝ) (F : Vec n α → ℝ) :
    avg p (fun x => c * F x) = c * avg p F := by
  simp only [avg, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma scale' (p : α → ℝ) (F : Vec n α → ℝ) (c : ℝ) :
    avg p (fun x => F x * c) = avg p F * c := by
  simp only [avg, sum_mul, mul_assoc]

lemma avsum (p : α → ℝ) {ι : Type} (s : Finset ι) (F : ι → Vec n α → ℝ) :
    avg p (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, avg p (F i) := by
  simp only [avg, mul_sum]
  rw [sum_comm]

lemma avnn {p : α → ℝ} (hp : ∀ i, 0 ≤ p i) {F : Vec n α → ℝ} (h : ∀ t, 0 ≤ F t) :
    0 ≤ avg p F :=
  sum_nonneg fun t _ => mul_nonneg (prod_nonneg fun _ _ => hp _) (h t)

lemma avcongr {p : α → ℝ} {F G : Vec n α → ℝ} (h : ∀ t, F t = G t) :
    avg p F = avg p G := congrArg _ (funext h)

lemma avswap (p : α → ℝ) (q : β → ℝ) (F : Vec n α → Vec n β → ℝ) :
    avg p (fun x => avg q (F x)) = avg q (fun y => avg p (fun x => F x y)) := by
  simp only [avg, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem push₂ [DecidableEq γ] (p : α → ℝ) (q : β → ℝ) (r : γ → ℝ)
    (f : Fin n → α → β → γ)
    (h : ∀ i z, (∑ x, ∑ y, if f i x y = z then p x * q y else 0) = r z)
    (F : Vec n γ → ℝ) :
    avg p (fun x => avg q (fun y => F (fun i => f i (x i) (y i)))) = avg r F := by
  let H (x : Vec n α) (y : Vec n β) (z : Vec n γ) :=
    ∏ i, if f i (x i) (y i) = z i then p (x i) * q (y i) else 0
  have entry (x : Vec n α) (y : Vec n β) (z : Vec n γ) :
      H x y z = if (fun i => f i (x i) (y i)) = z then
        (∏ i, p (x i)) * ∏ i, q (y i) else 0 := by
    split
    · subst z; simp [H, prod_mul_distrib]
    · rename_i hn
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
      exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  have marg (z : Vec n γ) : ∏ i, r (z i) = ∑ x, ∑ y, H x y z := by
    have e := prod_congr (show (univ : Finset (Fin n)) = univ from rfl) (fun i _ => (h i (z i)).symm)
    exact e.trans (by simp only [Fintype.prod_sum]; rfl)
  unfold avg
  simp_rw [marg, sum_mul]
  conv_rhs => rw [sum_comm]
  simp only [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  conv_rhs => rw [sum_comm]
  simp [entry, ite_mul, mul_assoc]

def splice (s : Finset (Fin n)) (x y : Vec n α) : Vec n α :=
  fun i => if i ∈ s then x i else y i

lemma resample [DecidableEq α] (p : α → ℝ) (hp : ∑ z, p z = 1)
    (s : Finset (Fin n)) (F : Vec n α → ℝ) :
    avg p (fun x => avg p (fun y => F (splice s x y))) = avg p F := by
  apply push₂ p p p (fun i a b => if i ∈ s then a else b)
  intro i z
  by_cases hi : i ∈ s
  · rw [sum_comm]; simp [hi, ← mul_sum, hp]
  · simp [hi, ← sum_mul, hp]

theorem one_coord (p : α → ℝ) (hp : ∑ z, p z = 1)
    (i : Fin n) (G : α → ℝ) :
    avg p (fun t : Vec n α => G (t i)) = ∑ z, p z * G z := by
  let K (j : Fin n) (a : α) := p a * if j = i then G a else 1
  have e := Fintype.prod_sum K
  have k (j : Fin n) (h : j ≠ i) : (∑ a, K j a) = 1 := by simp [K,h,hp]
  rw [prod_eq_single i (fun j _ h => k j h) (by simp)] at e
  simp only [K, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true, avg] at e ⊢
  exact e.symm

lemma replace [DecidableEq α] (p : α → ℝ) (hp : ∑ z, p z = 1)
    (i : Fin n) (F : Vec n α → ℝ) :
    avg p F = avg p (fun x => ∑ z, p z * F (Function.update x i z)) := by
  symm
  refine Eq.trans ?_ (resample p hp (univ.erase i) F)
  refine avcongr fun x => ?_
  rw [← one_coord p hp i (fun z => F (Function.update x i z))]
  refine avcongr fun y => congrArg F ?_
  funext j
  by_cases h : j = i <;> simp [splice,h]

def P (z : Fin 3) : ℝ := if z = 0 then 3/4 else 1/8
lemma Psum : ∑ z, P z = 1 := by norm_num [P, Fin.sum_univ_succ]
lemma Pnn (z) : 0 ≤ P z := by unfold P; split <;> norm_num

def R (a : Fin n → ℝ) (s : Finset (Fin n)) (t : Vec n (Fin 3)) :=
  ∑ j ∈ s, a j * val (t j)

lemma R_update (a : Fin n → ℝ) (s : Finset (Fin n)) (i : Fin n) (hi : i ∉ s)
    (t : Vec n (Fin 3)) (z : Fin 3) : R a s (Function.update t i z) = R a s t := by
  exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]

lemma R_insert (a : Fin n → ℝ) (s : Finset (Fin n)) (i : Fin n) (hi : i ∉ s)
    (t : Vec n (Fin 3)) (z : Fin 3) :
    R a (insert i s) (Function.update t i z) = a i * val z + R a s t := by
  rw [← R_update a s i hi t z]
  simp only [R, sum_insert hi, Function.update_self]

lemma R_flip (a : Fin n → ℝ) (s : Finset (Fin n)) (F : ℝ → ℝ) :
    avg P (fun x => F (-R a s x)) = avg P (fun x => F (R a s x)) := by
  have h (i : Fin n) (z : Fin 3) :
      (∑ x : Fin 3, ∑ y : Fin 3, if flip x = z then P x * P y else 0) = P z := by
    fin_cases z <;> norm_num [P, Third.flip, Fin.sum_univ_succ]
  have e := push₂ P P P (fun _ : Fin n => fun x _ => flip x) h (fun t => F (R a s t))
  simp only [avg_const P Psum] at e
  have v (z : Fin 3) : val (flip z) = -val z := by fin_cases z <;> norm_num [Third.val, Third.flip]
  simpa only [R, v, mul_neg, sum_neg_distrib] using e

theorem R_split (a : Fin n → ℝ) {s t : Finset (Fin n)} (hd : Disjoint s t) (F : ℝ → ℝ) :
    avg P (fun x => F (R a (s ∪ t) x)) =
    avg P (fun x => avg P (fun y => F (R a s x + R a t y))) := by
  refine (resample P Psum s (fun z => F (R a (s ∪ t) z))).symm.trans ?_
  refine avcongr fun x => avcongr fun y => congrArg F ?_
  rw [R, sum_union hd]
  exact congrArg₂ (· + ·)
    (sum_congr rfl fun j hj => by simp [splice,hj])
    (sum_congr rfl fun j hj => by simp [splice,disjoint_left.mp hd.symm hj])

end Near
