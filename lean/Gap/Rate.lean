import Gap.Copy
import Half.Flat
import Half.MixedReduce
import Half.MixedEnds
import Half.TestUniform
import Half.TwoContacts

/-! # The rate: a positive nonincreasing function of the mass

`rate d` is at most 10⁻¹⁶/d² and at most the constants which the finitely
many flat blocks and blocks with weights at most two of mass at most d
leave. It depends on the mass alone, so not on unused coordinates. -/
namespace Halfspace.Two
open Real

/-- A strict comparison leaves room for a larger target. -/
lemma room {A B : ℝ} (hA : 0 < A) (h : √(A*(2/π)) < B) :
    ∃ c : ℝ, 0 < c ∧ √(A*(2/π+c)) < B := by
  have hB : 0 < B := (sqrt_nonneg _).trans_lt h
  have h' := (sqrt_lt' hB).mp h
  refine ⟨(B^2-A*(2/π))/(2*A), div_pos (by linarith) (by positivity), (sqrt_lt' hB).mpr ?_⟩
  have e : A*(2/π+(B^2-A*(2/π))/(2*A)) = (A*(2/π)+B^2)/2 := by field_simp; ring
  rw [e]; linarith

/-- One constant for all q, v and δ. -/
def Uniform (h m : ℕ) (r c : ℝ) : Prop :=
  ∀ {q : ℕ} (v : Fin (h+m+q) → ℝ) (δ : ℝ), dot v v = 1 →
    dot (G.mixed h m q) v = 0 → 0 < δ → δ ≤ r →
    Strict (G.mixed h m q + δ • v) → 2/π+c < W (G.mixed h m q + δ • v)

open Classical in
/-- A uniform constant if there is one, else zero. It cannot depend on q. -/
noncomputable def gap (h m : ℕ) (r : ℝ) : ℝ :=
  if e : ∃ c : ℝ, 0 < c ∧ Uniform h m r c then e.choose else 0

lemma gap_spec {h m : ℕ} {r : ℝ} (e : ∃ c : ℝ, 0 < c ∧ Uniform h m r c) :
    0 < gap h m r ∧ Uniform h m r (gap h m r) := by
  unfold gap
  rw [dite_eq_left e]
  exact e.choose_spec


/-- What a flat block of n ones leaves at test radius μ. -/
noncomputable def flatRoom (n : ℕ) (μ : ℝ) : ℝ :=
  if 2/π < Y.pn n^2*(n+μ^2) then (Y.pn n^2*(n+μ^2)-2/π)/2 else 1

lemma flatRoom_pos (n : ℕ) (μ : ℝ) : 0 < flatRoom n μ := by
  unfold flatRoom; split_ifs with h
  · linarith
  · exact one_pos

lemma flatRoom_spec {n : ℕ} {μ : ℝ} (h : 2/π < Y.pn n^2*(n+μ^2)) :
    2/π+flatRoom n μ < Y.pn n^2*(n+μ^2) := by
  unfold flatRoom; rw [ite_eq_left h]; linarith

/-- The test radii used for flat blocks. -/
noncomputable def radii : Fin 5 → ℝ := ![0.726, √0.51, 72041/100000, 71736/100000, 71544/100000]

/-- L is below every target of the flat block that exceeds 2/π. -/
def FlatLevel (n : ℕ) (L : ℝ) : Prop :=
  ∀ i, 2/π < Y.pn n^2*(n+radii i^2) → L < Y.pn n^2*(n+radii i^2)

/-- What an odd flat block of 2j+1 ones, doubled, leaves. -/
noncomputable def oddRoom (j : ℕ) : ℝ :=
  (((2*(j:ℝ)+1)*tie j)^2/((2*(j:ℝ)+1)+0.35^2) - 2/π)/2

lemma oddRoom_pos (j : ℕ) : 0 < oddRoom j := by
  have h := (lt_div_iff₀ (by positivity)).mpr (G.odd_room j)
  unfold oddRoom; linarith

lemma oddRoom_spec (j : ℕ) :
    (2/π+oddRoom j) * ((2*(j:ℝ)+1)+0.35^2) < ((2*(j:ℝ)+1)*tie j)^2 := by
  have h := oddRoom_pos j
  rw [← lt_div_iff₀ (by positivity)]
  unfold oddRoom at h ⊢; linarith

def OddLevel (n : ℕ) (L : ℝ) : Prop :=
  ∀ j, n = 2*j+1 → L * ((2*(j:ℝ)+1)+0.35^2) < ((2*(j:ℝ)+1)*tie j)^2

noncomputable def mixedRoom (h m : ℕ) : ℝ :=
  if 0 < gap h m (Table.radius h m) then gap h m (Table.radius h m) else 1

lemma mixedRoom_pos (h m : ℕ) : 0 < mixedRoom h m := by
  unfold mixedRoom; split_ifs with e
  · exact e
  · exact one_pos

noncomputable def room1 (j : ℕ) : ℝ :=
  min (min (oddRoom (j/2)) (Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ fun i => flatRoom j (radii i)))
    ((Finset.range (j+1)).inf' ⟨0, by simp⟩ fun h => mixedRoom h (j-4*h))

lemma room1_pos (j : ℕ) : 0 < room1 j := by
  unfold room1
  refine lt_min (lt_min (oddRoom_pos _) ((Finset.lt_inf'_iff _).mpr fun i _ => flatRoom_pos _ _)) ?_
  exact (Finset.lt_inf'_iff _).mpr fun h _ => mixedRoom_pos _ _

noncomputable def rate (d : ℝ) : ℝ :=
  min (1e-16/(max 1 d)^2) ((Finset.range (⌊d⌋₊+1)).inf' ⟨0, by simp⟩ room1)

lemma rate_pos (d : ℝ) : 0 < rate d :=
  lt_min (by positivity) ((Finset.lt_inf'_iff _).mpr fun j _ => room1_pos j)

lemma rate_anti {a b : ℝ} (h : a ≤ b) : rate b ≤ rate a := by
  unfold rate
  refine min_le_min ?_ ?_
  · gcongr
  · exact Finset.inf'_mono _ (Finset.range_mono (Nat.succ_le_succ (Nat.floor_le_floor h))) _

lemma rate_small {d : ℝ} (h : 1 ≤ d) : rate d ≤ 1e-16/d^2 := by
  have : rate d ≤ 1e-16/(max 1 d)^2 := min_le_left _ _
  rwa [max_eq_right h] at this

lemma rate_room (j : ℕ) : rate j ≤ room1 j := by
  unfold rate
  refine (min_le_right _ _).trans ?_
  exact Finset.inf'_le _ (Finset.mem_range.mpr (by rw [Nat.floor_natCast]; omega))

lemma rate_flat (j : ℕ) : FlatLevel j (2/π+rate j) := fun i h =>
  lt_of_le_of_lt (add_le_add le_rfl ((rate_room j).trans (((min_le_left _ _).trans (min_le_right _ _)).trans
    (Finset.inf'_le _ (Finset.mem_univ i))))) (flatRoom_spec h)

lemma FlatLevel.mono {n : ℕ} {L M : ℝ} (h : FlatLevel n M) (hl : L ≤ M) : FlatLevel n L :=
  fun i hi => hl.trans_lt (h i hi)

lemma rate_odd (n : ℕ) : OddLevel n (2/π+rate n) := by
  rintro j rfl
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (add_le_add le_rfl
    ((rate_room _).trans ((min_le_left _ _).trans (min_le_left _ _)))) (by positivity)) ?_
  rw [show (2*j+1)/2 = j by omega]
  exact oddRoom_spec j

lemma OddLevel.mono {n : ℕ} {L M : ℝ} (h : OddLevel n M) (hl : L ≤ M) : OddLevel n L :=
  fun j hj => (mul_le_mul_of_nonneg_right hl (by positivity)).trans_lt (h j hj)

lemma rate_le (d : ℝ) : rate d ≤ 1e-16 := by
  refine (min_le_left _ _).trans (div_le_self (by norm_num) ?_)
  exact one_le_pow₀ (le_max_left _ _)

/-- The rational value of 2/π behind all whole-number checks lies above every level. -/
lemma level_le (d : ℝ) : 2/π + rate d ≤ 2*10^14/314159265358979 := by
  have h : 2/π ≤ 2/3.14159265358979323 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [pi_gt_d20])
  refine (add_le_add h (rate_le d)).trans ?_
  norm_num

lemma level_lt (d : ℝ) : 2/π + rate d < 0.63662 := (level_le d).trans_lt (by norm_num)

lemma rate_mixed (h m : ℕ) (hp : 0 < gap h m (Table.radius h m)) :
    rate ((4*h+m : ℕ) : ℝ) ≤ gap h m (Table.radius h m) := by
  refine (rate_room _).trans ((min_le_right _ _).trans ?_)
  refine (Finset.inf'_le _ (Finset.mem_range.mpr (show h < 4*h+m+1 by omega))).trans ?_
  rw [Nat.add_sub_cancel_left]
  unfold mixedRoom
  rw [ite_eq_left hp]

/-- `Stable` with a gap that depends on the mass alone. -/
def _root_.Gap.Halfspace.Two.Stable {n : ℕ} (k : Fin n → ℤ) (r : ℝ) : Prop :=
  ∀ w, dot (vec k) w = 0 → dot w w ≤ r^2 → Strict (vec k + w) →
    2/π + rate (mass k) < W (vec k + w)

end Halfspace.Two
