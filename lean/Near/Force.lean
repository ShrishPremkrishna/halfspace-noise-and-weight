import Near.Gaussian
import Near.Transport
import Near.Energy

/-! Discrepancy of the two generators on the smooth test. -/
noncomputable section
namespace Near
open Real Finset Regular Regular.Noise
variable {n : ℕ} {a : Fin n → ℝ} {t : ℝ}

def smooth (a : Fin n → ℝ) (t : ℝ) (x : Cube n) := H t 0 (lin a x)
def force (a : Fin n → ℝ) (t : ℝ) (x : Cube n) := N (smooth a t) x - J t (lin a x)
def err (a : Fin n → ℝ) (t : ℝ) (x : Cube n) := T t (sgn a) x - smooth a t x

lemma force_sum (ht : t ∈ window) (ha : ∑ i, a i^2 = 1) (x : Cube n) :
    force a t x = ∑ i, ((smooth a t x - smooth a t (fl i x))/2 -
      (a i * sg (x i) * jet t 1 (lin a x) - a i^2 * jet t 2 (lin a x))) := by
  rw [force, ← J_spatial (show t^2 < 1 by linarith [(window_sq ht).2]),
    sum_sub_distrib,sum_sub_distrib,← sum_mul,← sum_mul,ha,one_mul]
  rfl

lemma force_size (ht : t ∈ window) (ha : ∑ i, a i^2 = 1) (x : Cube n) :
    |force a t x| ≤ 100 * √(mass4 a) := by
  rw [force_sum ht ha]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (sum_abs_cube a ha) (by norm_num)))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have he := taylor2 (by norm_num : (0:ℝ) ≤ 16) (jet_d t 0) (jet_d t 1) (jet_d t 2)
    (jet3 (window_pos ht).le ht.2 3 (by decide)) (lin a x) (-(2*(a i * sg (x i))))
  rw [← sub_eq_add_neg,← lin_fl,abs_neg,abs_mul,abs_mul,abs_sg,mul_one,
    abs_of_pos (by norm_num : (0:ℝ) < 2)] at he
  have hsq : (-(2*(a i * sg (x i))))^2 = 4 * a i^2 := by
    rw [neg_sq,mul_pow,mul_pow,sg_sq]; ring
  rw [hsq] at he
  change |(jet t 0 (lin a x) - jet t 0 (lin a (fl i x)))/2 - _| ≤ _
  rw [abs_le] at he ⊢
  constructor <;> linarith only [he,show 0 ≤ |a i|^3 by positivity]

lemma force_cubic (ht : t ∈ window) (ha : ∑ i, a i^2 = 1) (x : Cube n) :
    |force a t x - (2/3) * (Z a x * jet t 3 (lin a x))| ≤ 800 * mass4 a := by
  rw [force_sum ht ha,show Z a x = ∑ i, a i^3 * sg (x i) from rfl,sum_mul,mul_sum,
    ← sum_sub_distrib,mass4,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  have he := taylor3 (by norm_num : (0:ℝ) ≤ 100) (jet_d t 0) (jet_d t 1) (jet_d t 2)
    (jet_d t 3) (jet5 (window_pos ht).le ht.2 4 (by decide)) (lin a x) (-(2*(a i * sg (x i))))
  rw [← sub_eq_add_neg,← lin_fl,abs_neg,abs_mul,abs_mul,abs_sg,mul_one,
    abs_of_pos (by norm_num : (0:ℝ) < 2),mul_pow 2,Even.pow_abs (by decide : Even 4)] at he
  have hsq : (-(2*(a i * sg (x i))))^2 = 4 * a i^2 := by
    rw [neg_sq,mul_pow,mul_pow,sg_sq]; ring
  rw [pow_succ _ 2,hsq] at he
  change |((jet t 0 (lin a x) - jet t 0 (lin a (fl i x)))/2 -
      (a i * sg (x i) * jet t 1 (lin a x) - a i^2 * jet t 2 (lin a x))) -
      2/3 * (a i^3 * sg (x i) * jet t 3 (lin a x))| ≤ 800 * a i^4
  rw [abs_le] at he ⊢
  constructor <;> linarith only [he]

lemma force_mean (ht : t ∈ window) (ha : ∑ i, a i^2 = 1) :
    |Ex (fun x => smooth a t x * force a t x)| ≤ 1200 * mass4 a := by
  have hc : Lip (prodJet t 3) 356 := by
    apply Lip.of_deriv (fun x => (prod_first t 3 x).differentiableAt)
    intro x
    rw [(prod_first t 3 x).deriv]
    refine (abs_add_le _ _).trans ?_
    have h := jet3 (window_pos ht).le ht.2
    have h₁ := mul_le_mul (h 1 (by decide) x) (h 3 (by decide) x) (abs_nonneg _) (by norm_num)
    have h₂ := mul_le_mul (H_bound t 0 x) (jet5 (window_pos ht).le ht.2 4 (by decide) x)
      (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at h₁ h₂
    change |jet t 1 x * jet t 3 x| + |H t 0 x * jet t 4 x| ≤ _
    linarith only [h₁,h₂]
  have he := Z_Lip hc a
  have hh := Ex_abs_bound fun x => show |smooth a t x * force a t x -
      2/3 * (prodJet t 3 (lin a x) * Z a x)| ≤ 800 * mass4 a by
    have hq := force_cubic ht ha x
    have hh := mul_le_mul (H_bound t 0 (lin a x)) hq (abs_nonneg _) zero_le_one
    rw [← abs_mul,one_mul] at hh
    exact le_trans (le_of_eq (congrArg abs (by simp [smooth,prodJet,jet]; ring))) hh
  rw [Ex_sub,Ex_mul_left] at hh
  rw [abs_le] at he hh ⊢
  constructor <;> linarith only [he,hh,mass4_nonneg a]

lemma err_deriv (ht : t ∈ window) (a : Fin n → ℝ) (x : Cube n) :
    HasDerivAt (fun u => err a u x) ((N (err a t) x + force a t x)/t) t := by
  refine ((T_flow (window_pos ht) (sgn a) x).sub (H_time ht (lin a x))).congr_deriv ?_
  unfold err
  rw [N_sub,force]; ring

lemma err_size (ht : t ∈ window) (a : Fin n → ℝ) (x : Cube n) : |err a t x| ≤ 2 := by
  have he := T_abs_bound (g := sgn a) (abs_window ht) (fun _ => sign_bound _) x
  exact (abs_sub _ _).trans (by unfold smooth; linarith only [he,H_bound t 0 (lin a x)])

lemma err_energy (ha : ∑ i, a i^2 = 1) (hB : 1/10^172 ≤ mass4 a)
    (ht : t ∈ window) (ht' : t ≤ 18/25) :
    energy (err a t) ≤ 10000 * size (mass4 a) (err a t) :=
  energy_bound hB (by simpa only [dot_self_eq,ha,one_pow] using mass4_le_dot_sq a)
    (err a) (force a) (fun _ h => err_deriv h a) (fun _ h => err_size h a)
    (fun _ h => force_size h ha) ht ht'

end Near
