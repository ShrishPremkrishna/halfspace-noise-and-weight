import Every.Row
import Third.Proof

/-! A variable-parameter Gram matrix for the three sparse vectors.
The second slot has weight 2p, the third p(1-2p)/8. -/
noncomputable section
namespace Regular.Noise.Every
open Finset Third
variable {n : ℕ}

def weights (p : ℝ) : Fin 3 → ℝ := ![1,2*p,p*(1-2*p)/8]
def binary (x : Bool) : Fin 3 → ℝ := ![1/2,sg x/2,0]
def ternary (p : ℝ) (z : Fin 3) : Fin 3 → ℝ :=
  ![if z = 0 then 1-p else p/2, Third.val z / 4, if z = 0 then -2 else 1]
def law (p : ℝ) (j : Fin 7) : ℝ := if j = 0 then 1-3*p/2 else p/4
def bits (p : ℝ) (x : Bool × Bool) : ℝ := if x.1 = x.2 then (1-p)/2 else p/2

lemma weights_nn {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/2) (j) : 0 ≤ weights p j := by
  have h : 0 ≤ 1-2*p := by linarith
  fin_cases j <;> norm_num [weights] <;> positivity

lemma law_nn {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/2) (j) : 0 ≤ law p j := by
  unfold law; split <;> linarith

lemma law_sum (p : ℝ) : ∑ j, law p j = 1 := by
  norm_num [law, Fin.sum_univ_succ]; ring
lemma bits_sum (p : ℝ) : ∑ j, bits p j = 1 := by
  norm_num [bits, Fintype.sum_prod_type, Fintype.sum_bool]; ring

def GoodEdge (p : ℝ) (u v : Fin 7 → Fin 3) : Prop :=
  ∀ x y, (∑ j, if u j = x ∧ flip (v j) = y then law p j else 0) =
    gram (weights p) (ternary p) (ternary p) x y

set_option maxHeartbeats 800000 in
lemma edges (p : ℝ) :
    GoodEdge p U V ∧ GoodEdge p V Third.T ∧ GoodEdge p Third.T U := by
  refine ⟨?_, ?_, ?_⟩ <;> intro x y <;> fin_cases x <;> fin_cases y <;>
    norm_num [U,V,Third.T,Third.flip,law,gram,weights,ternary,Third.val,Fin.sum_univ_succ] <;> ring

lemma edge_mean (p : ℝ) (u v : Fin 7 → Fin 3) (h : GoodEdge p u v)
    (a : Fin n → ℝ) :
    avg (law p) (fun t => sparse a (u ∘ t) * sparse a (v ∘ t)) =
    -pair (gram (weights p) (ternary p) (ternary p)) (sparse a) (sparse a) := by
  have e := push (law p) u (flip ∘ v) _ h (sparse a) (sparse a)
  change avg _ (fun t => sparse a (u ∘ t) * sparse a (flip ∘ (v ∘ t))) = _ at e
  simp only [sparse_odd, mul_neg, avg_neg] at e
  linarith only [e]

theorem sparse_triangle {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/2) (a : Fin n → ℝ) :
    pair (gram (weights p) (ternary p) (ternary p)) (sparse a) (sparse a) ≤ 1/3 := by
  have h := avg_mono (law_nn hp hp') (fun t : Vec n (Fin 7) =>
    three_bounds _ _ _ (sparse_bound a (U ∘ t)) (sparse_bound a (V ∘ t))
      (sparse_bound a (Third.T ∘ t)))
  obtain ⟨e,f,g⟩ := edges p
  rw [avg_const _ (law_sum p), avg_add, avg_add, edge_mean _ _ _ e, edge_mean _ _ _ f,
    edge_mean _ _ _ g] at h
  linarith

def binaryLaw (r : ℝ) (x y : Bool) := (1+r*sg x*sg y)/4

lemma law_stab (r : ℝ) (g : Cube n → ℝ) :
    pair (binaryLaw r) g g = stab r g := by
  rw [stab_eq_kernel]
  have eq : (4:ℝ)^n = (2^n:ℝ)^2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  simp only [pair, Ex, binaryLaw, prod_div_distrib, prod_const, card_univ, Fintype.card_fin,
    kernel, sum_div, mul_sum, eq]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  ring

lemma gram_stab (p : ℝ) (g : Cube n → ℝ) :
    pair (gram (weights p) binary binary) g g = stab (2*p) g := by
  have h : gram (weights p) binary binary = binaryLaw (2*p) := by
    funext x y
    simp [gram,weights,binary,binaryLaw,Fin.sum_univ_succ]
    ring
  rw [h, law_stab]

lemma bit_stab (p : ℝ) (g : Cube n → ℝ) :
    avg (bits p) (fun t => g (Prod.fst ∘ t) * g (Prod.snd ∘ t)) = stab (1-2*p) g := by
  rw [← law_stab]
  apply push
  intro x y
  cases x <;> cases y <;> norm_num [bits,binaryLaw,sg,Fintype.sum_prod_type,Fintype.sum_bool] <;> ring

lemma mixed_left (p : ℝ) (g : Cube n → ℝ) (a : Fin n → ℝ) :
    avg (bits p) (fun t => g (Prod.fst ∘ t) * sparse a (diff ∘ t)) =
      pair (gram (weights p) binary (ternary p)) g (sparse a) := by
  apply push
  intro x y
  cases x <;> fin_cases y <;>
    norm_num [bits,diff,gram,weights,binary,ternary,Third.val,sg,Fin.sum_univ_succ,
      Fintype.sum_prod_type,Fintype.sum_bool] <;> ring

lemma mixed_right (p : ℝ) (g : Cube n → ℝ) (a : Fin n → ℝ) :
    avg (bits p) (fun t => g (Prod.snd ∘ t) * sparse a (flip ∘ diff ∘ t)) =
      pair (gram (weights p) binary (ternary p)) g (sparse a) := by
  apply push (bits p) Prod.snd (flip ∘ diff)
  intro x y
  cases x <;> fin_cases y <;>
    norm_num [bits,diff,Third.flip,gram,weights,binary,ternary,Third.val,sg,Fin.sum_univ_succ,
      Fintype.sum_prod_type,Fintype.sum_bool] <;> ring

end Regular.Noise.Every
