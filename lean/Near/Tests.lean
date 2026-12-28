import Near.Comparison
import Near.Skew

/-! Smooth tests on the cube for both the value and the derivative.
Removing a linear term before multiplication by the sign suffices. -/
noncomputable section
namespace Near
open Real Regular Regular.Noise
variable {n : ℕ} {a : Fin n → ℝ} {v : ℝ} {j : ℕ}

lemma jet_second (v x : ℝ) :
    jet v 2 x = - Regular.Noise.slope v ^ 2 * x * jet v 1 x := by
  rw [jet,H_iter v 0 1,gd_one,jet,H_iter v 0 0,gd_zero,sub_zero,Regular.Noise.slope]
  ring

lemma jet_odd (v : ℝ) (hj : j = 0 ∨ j = 2) (x : ℝ) : jet v j (-x) = -jet v j x := by
  rcases hj with rfl|rfl
  · exact H_negate v x
  rw [jet_second,jet_second,jet,H_iter v 0 0,gd_zero,H_iter v 0 0,gd_zero]
  simp only [sub_zero,mul_neg,neg_div,phi_neg]; ring

def remJet (v : ℝ) (j : ℕ) (x : ℝ) :=
  Real.sign x * (jet v j x - jet v (j+1) 0 * x)

lemma rem_deriv (v : ℝ) (hj : j = 0 ∨ j = 2) (x : ℝ) : HasDerivAt (remJet v j)
    (Real.sign x * (jet v (j+1) x - jet v (j+1) 0)) x := by
  have h₀ : jet v j 0 = 0 := by
    have he := jet_odd v hj 0
    rw [neg_zero] at he; linarith
  apply signed_deriv (f := fun y => jet v j y - jet v (j+1) 0 * y)
    (g := fun y => jet v (j+1) y - jet v (j+1) 0)
  · intro y
    simpa only [mul_one] using! (jet_d v j y).sub ((hasDerivAt_id' y).const_mul (jet v (j+1) 0))
  · simp [h₀]
  · simp

lemma rem_deriv2 (v : ℝ) (hj : j = 0 ∨ j = 2) (x : ℝ) :
    HasDerivAt (deriv (remJet v j)) (Real.sign x * jet v (j+2) x) x := by
  rw [show deriv (remJet v j) = _ from funext fun y => (rem_deriv v hj y).deriv]
  have hz : jet v (j+2) 0 = 0 := by
    rcases hj with rfl|rfl
    · exact H_second_zero _
    · exact H_fourth_zero _
  exact signed_deriv (fun y => (jet_d v (j+1) y).sub_const (jet v (j+1) 0))
    (sub_self _) hz x

lemma rem_test (hv : 0 ≤ v) (hv' : v ≤ 3/4) (hj : j = 0 ∨ j = 2) :
    SteinTest (remJet v j) 200 100 := by
  have hd : Differentiable ℝ (remJet v j) := fun x => (rem_deriv v hj x).differentiableAt
  have he : d2 (remJet v j) = fun x => Real.sign x * jet v (j+2) x :=
    funext fun x => (rem_deriv2 v hj x).deriv
  have hz : jet v (j+2) 0 = 0 := by
    rcases hj with rfl|rfl
    · exact H_second_zero _
    · exact H_fourth_zero _
  refine ⟨by norm_num,by norm_num,Lip.of_deriv hd ?_,?_,hd,
    fun x => (rem_deriv2 v hj x).differentiableAt,?_,?_⟩
  · intro x
    rw [(rem_deriv v hj x).deriv]
    refine (sign_prod_le _ _).trans ((abs_sub _ _).trans ?_)
    linarith only [jet5 hv hv' (j+1) (by omega) x, jet5 hv hv' (j+1) (by omega) 0]
  · intro x; rw [remJet,remJet,Real.sign_neg,jet_odd v hj]; ring
  · rw [he]
    have h (x) := (jet_d v (j+2) x).differentiableAt
    exact signed_cont (continuous_iff_continuousAt.mpr fun x => (h x).continuousAt) hz h
  · intro x hx
    rw [d3,he]
    have h := signed_deriv_ne hx (jet_d v (j+2) x)
    rw [h.deriv]
    exact ⟨h.differentiableAt,(sign_prod_le _ _).trans (jet5 hv hv' _ (by omega) _)⟩

lemma signed_value (hv : 0 ≤ v) (hv' : v ≤ 3/4) (hj : j = 0 ∨ j = 2)
    (ha : ∑ i, a i^2 = 1) :
    |Ex (fun x => sgn a x * jet v j (lin a x)) -
      Eg (fun x => Real.sign x * jet v j x)| ≤ 11000 * mass4 a := by
  let c := jet v (j+1) 0
  have h := rem_test hv hv' hj
  have h₀ (x) : Real.sign x * jet v j x = remJet v j x + c * |x| := by
    rw [remJet,← sign_mul_abs' x]; unfold c; ring
  have hg : Eg (fun x => Real.sign x * jet v j x) = Eg (remJet v j) + c * k0 := by
    rw [← Eg_abs]
    simp only [h₀, Eg, add_mul]
    rw [MeasureTheory.integral_add (h.lip.gint h.hL) (GInt.smul c phi_abs_int)]
    simp only [mul_assoc, MeasureTheory.integral_const_mul]
  have hc : |c| ≤ 100 := jet5 hv hv' _ (by omega) _
  have hb := (chow_mean a ha)
  rw [chow_at_normal] at hb
  have ht := mul_le_mul hc hb (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at ht
  rw [hg]
  simp only [sgn,h₀,Ex_add,Ex_mul_left]
  have he := compare_test h ha
  rw [abs_le] at he ht ⊢
  constructor <;> linarith only [he,ht,mass4_nonneg a]

def prodJet (v : ℝ) (j : ℕ) (x : ℝ) := jet v 0 x * jet v j x

lemma prod_first (v : ℝ) (j : ℕ) (x : ℝ) : HasDerivAt (prodJet v j)
    (jet v 1 x * jet v j x + jet v 0 x * jet v (j+1) x) x :=
  (jet_d v 0 x).mul (jet_d v j x)

lemma prod_second (v : ℝ) (j : ℕ) (x : ℝ) : HasDerivAt (deriv (prodJet v j))
    (jet v 2 x * jet v j x + 2 * (jet v 1 x * jet v (j+1) x) + jet v 0 x * jet v (j+2) x) x := by
  rw [show deriv (prodJet v j) = _ from funext fun y => (prod_first v j y).deriv]
  refine (((jet_d v 1 x).mul (jet_d v j x)).add
    ((jet_d v 0 x).mul (jet_d v (j+1) x))).congr_deriv ?_
  ring

lemma prod_third (v : ℝ) (j : ℕ) (x : ℝ) : HasDerivAt (d2 (prodJet v j))
    (jet v 3 x * jet v j x + 3 * (jet v 2 x * jet v (j+1) x) +
     3 * (jet v 1 x * jet v (j+2) x) + jet v 0 x * jet v (j+3) x) x := by
  rw [show d2 (prodJet v j) = _ from funext fun y => (prod_second v j y).deriv]
  refine ((((jet_d v 2 x).mul (jet_d v j x)).add
    (((jet_d v 1 x).mul (jet_d v (j+1) x)).const_mul 2)).add
    ((jet_d v 0 x).mul (jet_d v (j+2) x))).congr_deriv ?_
  ring

lemma prod_test (hv : 0 ≤ v) (hv' : v ≤ 3/4) (hj : j = 0 ∨ j = 2) :
    SteinTest (prodJet v j) 3200 12800 := by
  have hd : Differentiable ℝ (prodJet v j) := fun x => (prod_first v j x).differentiableAt
  have hm (k l : ℕ) (hk : k ≤ 3) (hl : l ≤ 5) (x : ℝ) :
      |jet v k x * jet v l x| ≤ 1600 := by
    rw [abs_mul]
    exact (mul_le_mul (jet3 hv hv' k hk x) (jet5 hv hv' l hl x)
      (abs_nonneg _) (by norm_num)).trans (by norm_num)
  refine ⟨by norm_num,by norm_num,Lip.of_deriv hd ?_,?_,hd,
    fun x => (prod_second v j x).differentiableAt,
    continuous_iff_continuousAt.mpr fun x => (prod_third v j x).continuousAt,?_⟩
  · intro x
    rw [(prod_first v j x).deriv]
    refine (abs_add_le _ _).trans ?_
    linarith only [hm 1 j (by decide) (by omega) x, hm 0 (j+1) (by decide) (by omega) x]
  · intro x; rw [prodJet, prodJet, jet_odd v hj, jet_odd v (j := 0) (Or.inl rfl), neg_mul_neg]
  · intro x _
    refine ⟨(prod_third v j x).differentiableAt,?_⟩
    rw [d3,(prod_third v j x).deriv,abs_le]
    constructor <;> linarith only [abs_le.mp (hm 3 j (by decide) (by omega) x),
      abs_le.mp (hm 2 (j+1) (by decide) (by omega) x),
      abs_le.mp (hm 1 (j+2) (by decide) (by omega) x),
      abs_le.mp (hm 0 (j+3) (by decide) (by omega) x)]

end Near
