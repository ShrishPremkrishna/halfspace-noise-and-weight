import Gap.Rate
import Half.TwoFinal

/-! # Weights at most two with a constant chosen before the free coordinates

`MixedAt` is replaced by the statement with one c > 0 for all numbers q
of unused coordinates and all perturbations. Only the three testing lemmas
and monotonicity are proved by hand (proofs copied, with 2/π + c in place
of 2/π). `copy_module` then restates everything else, and the kernel
rejects any proof in which the constant would depend on q. -/
namespace Halfspace.Two
open Real
section
variable {n : ℕ} {H N : Fin n → ℝ} {ρ t : ℝ}

private lemma null_cs {d x z y : ℝ} (hd : 0 < d) (hd' : d ≤ 0.7)
    (ht : 0 ≤ t) (hr : 0 < ρ) (hg : 0.49*(1+t^2*ρ) ≤ t^2)
    (hx : x^2+y = 1) (hz : z^2 ≤ ρ*y) :
    d*x ≤ (1+d*z)*t := by
  have hw : (x-t*z)^2 ≤ 1+t^2*ρ := by
    apply le_of_mul_le_mul_left _ hr
    linarith only [sq_nonneg (ρ*t*x+z),
      mul_le_mul_of_nonneg_left hz (show 0 ≤ 1+t^2*ρ by positivity),
      congrArg (fun u => ρ*(1+t^2*ρ)*u) hx]
  have hs : d*(x-t*z) ≤ t := by
    apply le_of_sq_le_sq _ ht
    rw [mul_pow]
    exact (mul_le_mul (by nlinarith : d^2 ≤ 0.49) hw (sq_nonneg _) (by norm_num)).trans hg
  linarith only [hs]

theorem null_switch_L {L : ℝ} (hn : 0 < dot N N) (ho : dot H N = 0)
    (hz : ∃ x, lin H x = 0)
    (hr : 0 < ρ) (ht : 0 ≤ t) (hg : 0.49*(1+t^2*ρ) ≤ t^2)
    (hN : ∀ x, lin N x ^ 2 ≤ ρ * dot N N * lin H x ^ 2)
    {Y : ℝ} (hy : ∀ v, dot v v = 1 → dot H v = 0 → dot N v = 0 → Y ≤ G.slope H v)
    (hs : √((dot H H+t^2)*L) < F H+t*Y)
    (a : Fin n → ℝ) (δ : ℝ) (ha : dot a a = 1) (hp : dot H a = 0)
    (hd : 0 < δ) (hd' : δ ≤ 0.7) (hf : Strict (H+δ • a)) :
    L < W (H+δ • a) := by
  let c := dot N a / dot N N
  let w := a - c • N
  have hc : c * dot N N = dot N a := div_mul_cancel₀ _ hn.ne'
  have hw : dot N w = 0 := by unfold w; rw [dot_sub_right,dot_smul_right,hc,sub_self]
  have hw' : dot H w = 0 := by unfold w; rw [dot_sub_right,dot_smul_right,ho,hp,mul_zero,sub_zero]
  have hsum : dot w w+c^2*dot N N = 1 := by
    unfold w
    rw [dot_sub_self,dot_smul_right,dot_comm a N,dot_smul_left,dot_smul_right,← hc,ha]
    ring
  have hzero (x : Cube n) (h : lin H x = 0) : lin N x = 0 := by
    have h' := hN x
    rw [h] at h'
    nlinarith
  have hpos : 0 < dot w w := by
    apply (dot_self_nonneg _).lt_of_ne
    intro h
    have he := (dot_self_eq_zero _).mp h.symm
    obtain ⟨x,hx⟩ := hz
    apply hf x
    have hax : a = c • N := sub_eq_zero.mp he
    rw [lin_add,lin_smul,hx,hax,lin_smul,hzero x hx]; ring
  let b := √(dot w w)
  let v := b⁻¹ • w
  have hb : 0 < b := sqrt_pos.mpr hpos
  have hb' : b^2 = dot w w := sq_sqrt hpos.le
  have hv : dot v v = 1 := by
    unfold v
    rw [dot_smul_left,dot_smul_right,← hb']; field_simp
  have hv' : dot H v = 0 := by unfold v; rw [dot_smul_right,hw',mul_zero]
  have hv'' : dot N v = 0 := by unfold v; rw [dot_smul_right,hw,mul_zero]
  have hsw (x : Cube n) : ∃ α : ℝ, lin (H+δ • a) x = α*lin H x + δ*b*lin v x ∧
      1*(δ*b) ≤ α*t := by
    let z := c*lin N x / lin H x
    have he : z*lin H x = c*lin N x := by
      by_cases h : lin H x = 0
      · rw [h,hzero x h,mul_zero,mul_zero]
      exact div_mul_cancel₀ _ h
    have hratio : z^2 ≤ ρ*(c^2*dot N N) := by
      by_cases h : lin H x = 0
      · unfold z; rw [h,div_zero,zero_pow (by decide)]; positivity
      unfold z
      rw [div_pow,div_le_iff₀ (sq_pos_of_ne_zero h)]
      linarith only [mul_le_mul_of_nonneg_left (hN x) (sq_nonneg c)]
    refine ⟨1+δ*z,?_,?_⟩
    · have hlin : b*lin v x = lin a x - c*lin N x := by
        unfold v w
        rw [lin_smul,lin_sub,lin_smul,mul_inv_cancel_left₀ hb.ne']
      rw [lin_add,lin_smul]
      linarith only [congrArg (δ * ·) he, congrArg (δ * ·) hlin]
    rw [one_mul]
    exact null_cs hd hd' ht hr hg (by rw [hb',hsum]) hratio
  have h := G.switch_test hf hv hv' (mul_pos hd hb) ht hsw
  rw [one_pow,one_mul,one_mul] at h
  by_contra! hbad
  exact hs.not_ge ((add_le_add le_rfl (mul_le_mul_of_nonneg_left (hy v hv hv' hv'') ht)).trans
    (h.trans (sqrt_le_sqrt (mul_le_mul_of_nonneg_left hbad
      (add_nonneg (dot_self_nonneg _) (sq_nonneg _))))))

end

lemma uniform_of_pos {h m : ℕ} {r : ℝ} (hp : 0 < gap h m r) : Uniform h m r (gap h m r) := by
  by_cases e : ∃ c : ℝ, 0 < c ∧ Uniform h m r c
  · exact (gap_spec e).2
  · unfold gap at hp
    rw [dif_neg e] at hp
    exact (lt_irrefl _ hp).elim

/-- The old shape, so that old proofs may still introduce q first. -/
@[irreducible] def _root_.Gap.Halfspace.Two.MixedAt (h m : ℕ) (r : ℝ) : Prop :=
  ∀ {q : ℕ} (v : Fin (h+m+q) → ℝ) (δ : ℝ), dot v v = 1 →
    dot (G.mixed h m q) v = 0 → 0 < δ → δ ≤ r →
    Strict (G.mixed h m q + δ • v) →
      0 < gap h m r ∧ 2/π+gap h m r < W (G.mixed h m q + δ • v)

lemma pack {h m : ℕ} {r : ℝ} (e : ∃ c : ℝ, 0 < c ∧ Uniform h m r c) :
    Gap.Halfspace.Two.MixedAt h m r := by
  unfold Gap.Halfspace.Two.MixedAt
  intro q v δ hv ho hd hl hf
  exact ⟨(gap_spec e).1,(gap_spec e).2 v δ hv ho hd hl hf⟩

/-- What the predicate is worth: one constant for every number of unused coordinates. -/
theorem uniform {h m : ℕ} {r : ℝ} (hw : Gap.Halfspace.Two.MixedAt h m r) :
    ∃ c : ℝ, 0 < c ∧ Uniform h m r c := by
  unfold Gap.Halfspace.Two.MixedAt at hw
  by_cases hp : 0 < gap h m r
  · exact ⟨_,hp,uniform_of_pos hp⟩
  · exact ⟨1,one_pos,fun v δ hv ho hd hl hf => (hp (hw v δ hv ho hd hl hf).1).elim⟩

lemma _root_.Gap.Halfspace.Two.MixedAt.mono {h m : ℕ} {r R : ℝ}
    (hw : Gap.Halfspace.Two.MixedAt h m R) (hr : r ≤ R) : Gap.Halfspace.Two.MixedAt h m r := by
  obtain ⟨c,hc,hw⟩ := uniform hw
  exact pack ⟨c,hc,fun v δ hv ho hd hl => hw v δ hv ho hd (hl.trans hr)⟩

lemma forget {h m : ℕ} {r : ℝ} (hw : Gap.Halfspace.Two.MixedAt h m r) : MixedAt h m r := by
  unfold Gap.Halfspace.Two.MixedAt at hw
  intro q v δ hv ho hd hl hf
  have h := hw v δ hv ho hd hl hf
  exact (lt_add_of_pos_right _ h.1).trans h.2

open Finset in
theorem _root_.Gap.Halfspace.Two.mixed_radial_at {r : ℝ} {h m : ℕ} (hh : 0 < h) (hm : 2 ≤ m)
    {t Y : ℝ} (ht : r ≤ t) (hy : G.SlopeBound h m Y)
    (hs : √((4*h+m+t^2)*(2/π)) < G.twoMean h m + t*Y) : Gap.Halfspace.Two.MixedAt h m r := by
  obtain ⟨c,hc₀,hs⟩ := room (by positivity) hs
  refine pack ⟨c,hc₀,?_⟩
  intro q v δ hv ho hδ hδ' hf
  have ht' := hδ.le.trans (hδ'.trans ht)
  have htest := G.switch_test hf hv ho hδ ht' (r := 1)
    (fun x => ⟨1, by rw [lin_add,lin_smul,one_mul], by simpa using hδ'.trans ht⟩)
  rw [G.mixed_norm, G.mixed_mean, one_pow,one_mul,one_mul] at htest
  push_cast at htest
  have hbound := mul_le_mul_of_nonneg_left (G.mixed_slope hh (by omega) hy v hv ho) ht'
  by_contra! hw
  exact hs.not_ge ((add_le_add le_rfl hbound).trans (htest.trans
    (sqrt_le_sqrt (mul_le_mul_of_nonneg_left hw (by positivity)))))

section
open Finset G
variable {h m q : ℕ}
theorem _root_.Gap.Halfspace.Two.mixed_null (hh : 0 < h) (hm : 2 ≤ m) (he : Even m)
    (d : Fin h → ℝ) (e : Fin m → ℝ) (hn : 0 < dot d d + dot e e)
    (ho : 2*(∑ i, d i) + ∑ i, e i = 0) (ρ t Y : ℝ)
    (hr : 0 < ρ) (ht : 0 ≤ t) (hg : 0.49*(1+t^2*ρ) ≤ t^2)
    (hb : ∀ (x : Cube h) (y : Cube m), (lin d x + lin e y)^2 ≤
      ρ*(dot d d+dot e e)*value x y^2)
    (hy : Restricted d e Y)
    (hs : √((4*h+m+t^2)*(2/π)) < twoMean h m+t*Y) : Gap.Halfspace.Two.MixedAt h m 0.7 := by
  obtain ⟨c,hc₀,hs⟩ := room (by positivity) hs
  refine pack ⟨c,hc₀,?_⟩
  intro q a δ ha hp hd hd' hf
  have hn' : 0 < dot (grouped q d e) (grouped q d e) := by
    rwa [grouped_dot,grouped,front_append,front_append,back_append]
  have ho' : dot (mixed h m q) (grouped q d e) = 0 := by
    rwa [dot_mixed,grouped,front_append,front_append,back_append]
  apply null_switch_L hn' ho' (mixed_zero hm he) hr ht hg (grouped_bound d e ρ hb)
    (restricted_slope hh (by omega) hy) _ a δ ha hp hd hd' hf
  rw [F,mixed_mean,mixed_norm]
  push_cast
  exact hs

end

namespace Tilt
open Finset
noncomputable section
section
variable {n : ℕ} {H D V T : Fin n → ℝ} {R δ α τ r t : ℝ}

lemma test_L {L : ℝ} {μ Y : ℝ} (hδ : 0 < δ) (hd : δ ≤ R) (hr : R ≤ μ)
    (hf : Strict (H+δ • V)) (hs : √((dot H H+μ^2)*L) < F H+μ*Y)
    {Z : Fin n → ℝ} (hsafe : Safe R H V Z) (ho : dot H Z = 0)
    (hu : dot Z Z = 1) (hy : Y ≤ support H V Z) : L < W (H+δ • V) := by
  have hx := switch_test hδ hd hr hf hsafe ho hu
  by_contra! hbad
  exact hs.not_ge ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hy
    ((hδ.le.trans hd).trans hr))).trans (hx.trans (sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left hbad (add_nonneg (dot_self_nonneg _) (sq_nonneg _))))))

theorem oriented_L {L : ℝ} {μ Y A B l b : ℝ} (hδ : 0 < δ) (hd : δ ≤ R) (hr : R ≤ μ)
    (hf : Strict (H+δ • V)) (hs : √((dot H H+μ^2)*L) < F H+μ*Y)
    (hv : dot V V = 1) (ho : dot H V = 0)
    (hd' : dot D D = 1) (he : dot H D = 0) (ha : 0 ≤ dot V D)
    (hz : ∃ x, lin H x = 0 ∧ lin D x = 0)
    (hl : ∀ x, lin H x ≠ 0 → R*|lin D x| ≤ 0.85*|lin H x|)
    (hA : A ≤ G.slope H D)
    (hB : ∀ T, dot T T = 1 → dot H T = 0 → dot D T = 0 → B ≤ remainder H D T)
    (hb : 0 ≤ B) (hu : l^2+b^2 = 1) (h1 : Y ≤ l*A+b*B)
    (h2 : Y ≤ 0.85*A+0.5267*B)
    (hsmall : dot V D < l → Y ≤ G.slope H V) : L < W (H+δ • V) := by
  rcases lt_or_ge (dot V D) l with ht|ht
  · apply test_L hδ hd hr hf hs (safe_self _ _ _) ho hv
    refine (hsmall ht).trans_eq ?_
    rw [G.slope,support]
    refine congrArg (fun z => _+z) (Ex_congr fun x => ?_)
    split_ifs <;> simp [sign_mul_self']
  obtain ⟨τ,T,hτ,hT,hDT,hHT,hV,hn⟩ := split hv ho hd' he hz hf
  have hb' := hB T hT hHT hDT
  have hg : 0.85^2+(√(1-0.85^2))^2 = (1:ℝ) := by rw [sq_sqrt (by norm_num)]; ring
  have h2' : Y ≤ 0.85*A+√(1-0.85^2)*B := h2.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (le_sqrt_of_sq_le (by norm_num)) hb))
  rcases lt_or_ge (dot V D) 0.85 with hc|hc
  · apply test_L hδ hd hr hf hs (safe_self _ _ _) ho hv
    have hy := Halfspace.Y.arc_lower hτ.le hn hu hg ht hc hb h1 h2'
    have hx := bound hV hτ hτ.le le_rfl hf
    rw [← hV] at hx
    exact hy.trans ((add_le_add (mul_le_mul_of_nonneg_left hA ha)
      (mul_le_mul_of_nonneg_left hb' hτ.le)).trans hx)
  · have hk := sqrt_nonneg (1-0.85^2)
    apply test_L hδ hd hr hf hs (safe hV hτ hn (by norm_num) hk hg hc (Or.inr hl))
    · rw [dot_add_right,dot_smul_right,dot_smul_right,he,hHT]; ring
    · rw [dot_add_self,dot_smul_left,dot_smul_right,dot_smul_right,
        dot_smul_left,dot_smul_right,dot_smul_left,hd',hDT,hT]
      linarith only [hg]
    · exact h2'.trans ((add_le_add (mul_le_mul_of_nonneg_left hA (by norm_num))
        (mul_le_mul_of_nonneg_left hb' hk)).trans
          (bound hV hτ hk (Halfspace.Y.trial_order ha hk (by norm_num) hn hg hc) hf))

end
section
open G Y
variable {h m q : ℕ} {g : ℝ}

theorem _root_.Gap.Halfspace.Two.Tilt.mixed_tilt {r : ℝ} (hh : 0 < h) (he : Even h) (hm : Even m)
    (hg : 0 < g) (hg' : g^2*h*m = 4*h+m)
    {μ Y A B l b : ℝ} (hr : r ≤ μ)
    (hs : √((4*h+m+μ^2)*(2/π)) < twoMean h m + μ*Y)
    (hl : ∀ (x : Cube h) (y : Cube m), value x y ≠ 0 →
      r*(g * |total x-2*h/(4*h+m:ℝ)*value x y|) ≤ 0.85*|value x y|)
    (hA : A ≤ g*(tieFirst h m - |offMean h m-2*h*twoMean h m/(4*h+m : ℝ)|))
    (hB : CommonBound h m B)
    (hb : 0 ≤ B) (hu : l^2+b^2 = 1) (h1 : Y ≤ l*A+b*B)
    (h2 : Y ≤ 0.85*A+0.5267*B)
    (hsmall : ∀ {q : ℕ} (V : Fin (h+m+q) → ℝ) (s : ℝ), |s| = g → dot V V = 1 →
      dot (mixed h m q) V = 0 → 0 ≤ dot V (contrast h m q s) →
      dot V (contrast h m q s) < l → Y ≤ G.slope (mixed h m q) V) : Gap.Halfspace.Two.MixedAt h m r := by
  obtain ⟨c,hc₀,hs⟩ := room (by positivity) hs
  refine pack ⟨c,hc₀,?_⟩
  intro q V δ hv ho hd hd' hf
  obtain ⟨s,hsg,ha⟩ := choose_sign (h := h) (m := m) (q := q) hg V
  have hne : s ≠ 0 := abs_pos.mp (hsg.symm ▸ hg)
  have hsn : s^2*h*m = 4*h+m := by rw [← sq_abs,hsg,hg']
  have htest : √((dot (mixed h m q) (mixed h m q)+μ^2)*(2/π+c)) < F (mixed h m q)+μ*Y := by
    rw [mixed_norm,F,mixed_mean]
    push_cast
    exact hs
  apply oriented_L hd hd' hr hf htest hv ho (contrast_unit hh hsn) contrast_perp ha
    (common_zero hh he hm) _ _ _ hb hu h1 h2 (hsmall V s hsg hv ho ha)
  · intro z
    obtain ⟨⟨w,b'⟩,rfl⟩ := (Halfspace.Y.join (finSumFinEquiv : Fin (h+m) ⊕ Fin q ≃ _)).surjective z
    obtain ⟨⟨x,y⟩,rfl⟩ := (Halfspace.Y.join (finSumFinEquiv : Fin h ⊕ Fin m ≃ _)).surjective w
    change lin (mixed h m q) (triple x y b') ≠ 0 →
      _ * |lin (contrast h m q s) (triple x y b')| ≤ _ * |lin (mixed h m q) (triple x y b')|
    rw [lin_mixed,contrast_lin hh,abs_mul,hsg]
    exact hl x y
  · rw [contrast_slope hh,hsg]
    apply hA.trans
    have hneg := neg_le_abs (s*(offMean h m-2*h*twoMean h m/(4*h+m : ℝ)))
    rw [abs_mul,hsg] at hneg
    linarith only [hneg]
  · intro T hn ht hc
    obtain ⟨h1,h2⟩ := centered_of_perp hne hh ht hc
    rw [remainder_eq hh hne T h1 h2]
    rw [dot_split,dot_split (k := h)] at hn
    exact hB _ _ _ h1 h2 hn

end
end
end Tilt
end Halfspace.Two

set_option maxHeartbeats 0
set_option maxRecDepth 100000
copy_module Half.MatrixRat over Halfspace.Two.MixedAt
copy_theorems Halfspace.Two.mixed_one_four Halfspace.Two.Lone.win6 Halfspace.Two.Lone.win8
  Halfspace.Two.Lone.win10 Halfspace.Two.Lone.win_large_at over Halfspace.Two.MixedAt

/-! Two proofs rewrite the goal after introducing q, so the goal is unfolded
inside them. The same proofs without that step. -/
namespace Halfspace.Two
theorem _root_.Gap.Halfspace.Two.Form.finite_win {h m : ℕ} (hh : 3 ≤ h) (hh' : h < 25)
    (hm : 6 ≤ m) (hm' : m < 160) (he : Even m) (hf : Form.far (m/2) h = false) {r : ℝ}
    (hr : r ≤ 0.7) : Gap.Halfspace.Two.MixedAt h m r := by
  have h2 : 2*(m/2) = m := Nat.mul_div_cancel' he.two_dvd
  have hc := Form.covered hh hh' (show 3 ≤ m/2 by omega) (by omega) hf
  rw [Form.cellTest,h2] at hc
  by_cases hs : h = 3 ∧ m/2 ≤ 5
  · rw [ite_eq_left hs] at hc
    exact Gap.Halfspace.Two.Form.split_win (by omega) (by omega) he hr (by norm_num) (by norm_num) hc
  · rw [ite_eq_right hs] at hc
    exact Gap.Halfspace.Two.Form.full_win (by omega) (by omega) he hr hc

theorem _root_.Gap.Halfspace.Two.mixed_one {m : ℕ} (hm : 4 ≤ m) (he : Even m) :
    Gap.Halfspace.Two.MixedWin 1 m := by
  obtain ⟨k,hk⟩ := he
  unfold Gap.Halfspace.Two.MixedWin
  rcases (show m = 4 ∨ m = 6 ∨ m = 8 ∨ m = 10 ∨ 12 ≤ m by omega) with rfl|rfl|rfl|rfl|h
  · exact Gap.Halfspace.Two.mixed_one_four
  · exact Gap.Halfspace.Two.Lone.win6
  · exact Gap.Halfspace.Two.Lone.win8
  · exact Gap.Halfspace.Two.Lone.win10
  · rw [show m = (k-1)+(k-1)+2 by omega]
    exact Gap.Halfspace.Two.MixedAt.mono (Gap.Halfspace.Two.Lone.win_large_at (by omega)) (twoRadius_le _)

end Halfspace.Two

copy_theorems Halfspace.Two.Table.Interior Halfspace.Two.Table.Profiles Halfspace.Two.Table.one Halfspace.Two.Table.four Halfspace.Two.mixed_two_lights_at
  over Halfspace.Two.MixedAt
theorem Gap.Halfspace.Two.Table.profiles (extra : Gap.Halfspace.Two.Table.Extras)
    (interior : Gap.Halfspace.Two.Table.Interior) : Gap.Halfspace.Two.Table.Profiles := by
  intro h m hh hm he
  rcases (show m=2 ∨ 4 ≤ m by obtain ⟨j,hj⟩ := he; omega) with rfl|h4
  · exact Gap.Halfspace.Two.MixedAt.mono (Gap.Halfspace.Two.mixed_two_lights_at hh) (_root_.Halfspace.Two.Table.at_most _ _)
  by_cases h1 : h=1
  · subst h; exact Gap.Halfspace.Two.Table.one extra h4 he
  rcases h4.eq_or_lt with rfl|h4
  · exact Gap.Halfspace.Two.Table.four extra (by omega)
  exact interior h m (by omega) (by obtain ⟨j,hj⟩ := he; omega) he

copy_theorems Halfspace.Two.Form.corner_win Halfspace.Two.Form.three_win Halfspace.Two.Form.six_win
  Halfspace.Two.Form.eight_win over Halfspace.Two.MixedAt
namespace Halfspace.Two.Form
theorem _root_.Gap.Halfspace.Two.Form.upper_win {h m : ℕ} (hh : 3 ≤ h) (hm : 6 ≤ m) (he : Even m) {r : ℝ} (hr : r ≤ 0.7) :
    Gap.Halfspace.Two.MixedAt h m r := by
  have h2 : 2*(m/2) = m := Nat.mul_div_cancel' he.two_dvd
  by_cases hf : far (m/2) h = true
  · simp only [far,List.any_cons,List.any_nil,Bool.or_false,Bool.or_eq_true,Bool.and_eq_true,
      decide_eq_true_eq] at hf

    rcases hf with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
    · exact Gap.Halfspace.Two.Form.corner_win c51 c52 (by norm_num) (by norm_num) a b he hr
    · exact Gap.Halfspace.Two.Form.corner_win c71 c72 (by norm_num) (by norm_num) a b he hr
    · exact Gap.Halfspace.Two.Form.corner_win c101 c102 (by norm_num) (by norm_num) a b he hr
    · exact Gap.Halfspace.Two.Form.corner_win c121 c122 (by norm_num) (by norm_num) a b he hr
    · exact Gap.Halfspace.Two.Form.corner_win c161 c162 (by norm_num) (by norm_num) a b he hr
    · exact Gap.Halfspace.Two.Form.corner_win c301 c302 (by norm_num) (by norm_num) a b he hr
  replace hf : far (m/2) h = false := by simpa using hf
  by_cases hb : h < 25 ∧ m < 160
  · exact Gap.Halfspace.Two.Form.finite_win hh hb.1 hm hb.2 he hf hr
  simp only [far,List.any_cons,List.any_nil,Bool.or_false,Bool.or_eq_false_iff,
    Bool.and_eq_false_iff,decide_eq_false_iff_not] at hf
  rcases (show h=3 ∧ 160 ≤ m ∨ m=6 ∧ 25 ≤ h ∨ m=8 ∧ 25 ≤ h by omega) with
    ⟨rfl,hs⟩ | ⟨rfl,hs⟩ | ⟨rfl,hs⟩
  · exact Gap.Halfspace.Two.Form.three_win hs he hr
  · exact Gap.Halfspace.Two.Form.six_win hs hr
  · exact Gap.Halfspace.Two.Form.eight_win hs hr
end Halfspace.Two.Form
copy_theorems Halfspace.Two.Form.pair_far Halfspace.Two.Form.pair_near over Halfspace.Two.MixedAt
theorem Gap.Halfspace.Two.Table.interior : Gap.Halfspace.Two.Table.Interior := by
  intro h m hh hm he
  rcases hh.eq_or_lt with rfl | h3
  · by_cases hf : 60 ≤ m
    · exact Gap.Halfspace.Two.MixedAt.mono (Gap.Halfspace.Two.Form.pair_far hf he
        (by norm_num : (0:ℝ) ≤ 0.7) le_rfl) (_root_.Halfspace.Two.Table.at_most _ _)
    apply Gap.Halfspace.Two.MixedAt.mono (Gap.Halfspace.Two.Form.pair_near hm (by omega) he)
    apply le_of_eq
    unfold _root_.Halfspace.Two.Table.radius _root_.Halfspace.Two.Table.milli
      _root_.Halfspace.Two.Form.pairRadius
    split_ifs <;> first | omega | norm_num
  · exact Gap.Halfspace.Two.Form.upper_win h3 hm he (_root_.Halfspace.Two.Table.at_most _ _)

copy_theorems Halfspace.Two.Table.extras over Halfspace.Two.MixedAt

/-- For every block with weights at most two there is one constant for all q. -/
theorem Gap.weights_two {h m : ℕ} (hh : 0 < h) (hm : 2 ≤ m) (he : Even m) :
    ∃ c : ℝ, 0 < c ∧ Halfspace.Two.Uniform h m (Halfspace.Two.Table.radius h m) c :=
  Halfspace.Two.uniform (Gap.Halfspace.Two.Table.profiles Gap.Halfspace.Two.Table.extras
    Gap.Halfspace.Two.Table.interior h m hh hm he)

#print axioms Gap.weights_two
