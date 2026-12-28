import Near.Frequency

/-! The cube generator with eigenvalue equal to the Fourier degree. -/
noncomputable section
namespace Near
open Real Finset Regular Regular.Noise
variable {n : ℕ}

def N (f : Cube n → ℝ) (x : Cube n) := ∑ i, (f x - f (fl i x))/2

lemma N_sub (f g : Cube n → ℝ) (x : Cube n) :
    N (fun y => f y - g y) x = N f x - N g x := by
  rw [N,N,N,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

lemma N_scale (c : ℝ) (f : Cube n → ℝ) (x : Cube n) :
    N (fun y => f y * c) x = N f x * c := by
  rw [N,N,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

lemma N_div (f : Cube n → ℝ) (c : ℝ) (x : Cube n) :
    N (fun y => f y / c) x = N f x / c := by simp only [div_eq_mul_inv,N_scale]

lemma N_mean (f g : Cube n → ℝ) :
    Ex (fun x => f x * N g x) =
      ∑ i, Ex (fun x => f x * ((g x - g (fl i x))/2)) := by
  simp only [N, mul_sum]
  exact Ex_sum _ (fun i x => f x * ((g x - g (fl i x))/2))

lemma N_adj (f g : Cube n → ℝ) :
    Ex (fun x => f x * N g x) = Ex (fun x => N f x * g x) := by
  rw [Ex_congr (fun x => (mul_comm (N f x) (g x))), N_mean, N_mean]
  refine sum_congr rfl fun i _ => ?_
  have h := Ex_equiv (fl i) (fun x => g x * f (fl i x))
  have he (x : Cube n) : fl i (fl i x) = x := (fl i).left_inv x
  simp only [he, mul_comm (g (fl i _))] at h
  simp only [← mul_div_assoc, mul_sub, Ex_div, Ex_sub, h]
  rw [Ex_congr (fun x => mul_comm (f x) (g x))]

lemma N_positive (f : Cube n → ℝ) : 0 ≤ Ex (fun x => f x * N f x) := by
  rw [N_mean]
  refine sum_nonneg fun i _ => ?_
  have h := Ex_mono (fun x => show (0:ℝ) ≤ f x * ((f x - f (fl i x))/2) +
      f (fl i x)^2/4 - f x^2/4 by nlinarith [sq_nonneg (f x - f (fl i x))])
  rw [Ex_const,Ex_sub,Ex_add,Ex_equiv (fl i) (fun x => f x^2/4)] at h
  linarith

lemma N_walsh (A : Finset (Fin n)) (x : Cube n) :
    N (walsh A) x = A.card * walsh A x := by
  have h (i : Fin n) : (walsh A x - walsh A (fl i x))/2 =
      if i ∈ A then walsh A x else 0 := by
    by_cases hi : i ∈ A
    · have he : walsh A (fl i x) = -walsh A x := by
        rw [walsh, walsh, ← mul_prod_erase A _ hi, ← mul_prod_erase A _ hi, sg_fl,
          ite_eq_left rfl, neg_mul]
        congr 2
        exact prod_congr rfl fun j hj => by rw [sg_fl, ite_eq_right (ne_of_mem_erase hj)]
      rw [he, ite_eq_left hi]; ring
    · have he : walsh A (fl i x) = walsh A x :=
        prod_congr rfl fun j hj => by rw [sg_fl, ite_eq_right (ne_of_mem_of_not_mem hj hi)]
      simp [he,hi]
  simp only [N,h,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]

lemma N_T (t : ℝ) (f : Cube n → ℝ) (x : Cube n) :
    N (T t f) x = ∑ A : Finset (Fin n), t^A.card * (A.card * walsh A x) * coeff f A := by
  simp only [N,T_expand,← sum_sub_distrib,sum_div]
  rw [sum_comm]
  refine sum_congr rfl fun A _ => ?_
  rw [← N_walsh,N,mul_sum,sum_mul]
  exact sum_congr rfl fun i _ => by ring

lemma T_flow {t : ℝ} (ht : 0 < t) (f : Cube n → ℝ) (x : Cube n) :
    HasDerivAt (fun u => T u f x) (N (T t f) x / t) t := by
  simp only [T_expand,N_T,sum_div]
  refine HasDerivAt.fun_sum fun A _ => ?_
  refine (((hasDerivAt_pow A.card t).mul_const (walsh A x)).mul_const (coeff f A)).congr_deriv ?_
  cases A.card with
  | zero => simp
  | succ k => rw [Nat.succ_sub_one,pow_succ]; field_simp

lemma Ex_deriv {t : ℝ} {F : ℝ → Cube n → ℝ} {G : Cube n → ℝ}
    (h : ∀ x, HasDerivAt (fun s => F s x) (G x) t) :
    HasDerivAt (fun s => Ex (F s)) (Ex G) t := by
  unfold Ex
  exact (HasDerivAt.fun_sum fun i _ => h i).div_const _

lemma N_deriv {t : ℝ} {F : ℝ → Cube n → ℝ} {G : Cube n → ℝ}
    (h : ∀ x, HasDerivAt (fun s => F s x) (G x) t) (x : Cube n) :
    HasDerivAt (fun s => N (F s) x) (N G x) t := by
  unfold N
  exact HasDerivAt.fun_sum fun i _ => ((h x).sub (h (fl i x))).div_const 2

lemma norm_deriv {t : ℝ} {F : ℝ → Cube n → ℝ} {G : Cube n → ℝ}
    (h : ∀ x, HasDerivAt (fun s => F s x) (G x) t) :
    HasDerivAt (fun s => Ex fun x => F s x ^ 2) (2 * Ex fun x => F t x * G x) t := by
  rw [← Ex_mul_left]
  apply Ex_deriv
  intro x
  refine ((h x).pow 2).congr_deriv ?_
  simp [mul_assoc]

lemma energy_deriv {t : ℝ} {F : ℝ → Cube n → ℝ} {G : Cube n → ℝ}
    (h : ∀ x, HasDerivAt (fun s => F s x) (G x) t) :
    HasDerivAt (fun s => Ex fun x => F s x * N (F s) x)
      (2 * Ex fun x => N (F t) x * G x) t := by
  have he : HasDerivAt (fun s => Ex fun x => F s x * N (F s) x)
      (Ex fun x => G x * N (F t) x + F t x * N G x) t := by
    apply Ex_deriv
    exact fun x => (h x).mul (N_deriv h x)
  rw [Ex_add, N_adj (F t) G, Ex_congr (fun x => mul_comm (G x) (N (F t) x)), ← two_mul] at he
  exact he

end Near
