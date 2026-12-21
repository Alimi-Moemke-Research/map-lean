/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.BasicPointDirection
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A basic feasible point of no greater cost

Choose a feasible point of no greater cost with as few strict inequalities
as possible, counting the coordinate bounds as well. If the tight rows
fail to span the free coordinates, a perturbation preserves every tight
inequality and reaches a new one. The argument works both with and
without unit upper bounds and allows zero objective coefficients.
-/

@[expose] public section
namespace MAP.BasicPoint

open Finset

/-- Move until the first decreasing slack reaches zero. The initial zero
slacks are stationary, so the set of positive slacks strictly shrinks. -/
private theorem first_zero {J : Type*} [Fintype J] (a d : J → ℝ)
    (ha : ∀ j, 0 ≤ a j) (hz : ∀ j, a j = 0 → d j = 0) (hn : ∃ j, d j < 0) :
    ∃ t : ℝ, 0 < t ∧ (∀ j, 0 ≤ a j + t * d j) ∧
      support (fun j => a j + t * d j) ⊂ support a := by
  let T := univ.filter fun j => d j < 0
  have hm (j : J) : j ∈ T ↔ d j < 0 := by simp [T]
  obtain ⟨j,hj⟩ := hn
  obtain ⟨k,hk,hmin⟩ :=
    T.exists_min_image (fun i => a i / (-d i)) ⟨j,(hm j).mpr hj⟩
  let t := a k / (-d k)
  have hk' := (hm k).mp hk
  have hp : 0 < -d k := neg_pos.mpr hk'
  have hak : 0 < a k := lt_of_le_of_ne (ha k) (fun h => hk'.ne (hz k h.symm))
  have ht : 0 < t := div_pos hak hp
  have he : a k + t * d k = 0 := by
    have h : t * (-d k) = a k := div_mul_cancel₀ _ hp.ne'
    linarith only [h]
  refine ⟨t,ht,?_,?_,?_⟩
  · intro i
    by_cases hi : d i < 0
    · have h : t * (-d i) ≤ a i :=
        (le_div_iff₀ (neg_pos.mpr hi)).mp (hmin i ((hm i).mpr hi))
      linarith only [h]
    · exact add_nonneg (ha i) (mul_nonneg ht.le (le_of_not_gt hi))
  · intro i hi
    rw [mem_support] at hi ⊢
    exact lt_of_le_of_ne (ha i) (fun h => by
      rw [hz i h.symm,mul_zero,add_zero] at hi
      exact hi.ne h)
  · intro h
    exact (mem_support.mp (h (mem_support.mpr hak))).ne' he

variable {E I : Type*} [Fintype E] [Fintype I]

private noncomputable def active (boxed : Bool) (x : E → ℝ) :=
  if boxed then fractional x else support x

/-- In the unboxed case a constant positive slack fills each unused
upper-bound slot. -/
private noncomputable def slack (boxed : Bool) (row : I → E → ℝ) (b : I → ℝ) (x : E → ℝ) :
    I ⊕ E ⊕ E → ℝ :=
  Sum.elim (fun i => (∑ e, row i e * x e) - b i)
    (Sum.elim x (fun e => if boxed then 1 - x e else 1))

private noncomputable def slope (boxed : Bool) (row : I → E → ℝ) (d : E → ℝ) :
    I ⊕ E ⊕ E → ℝ :=
  Sum.elim (fun i => ∑ e, row i e * d e)
    (Sum.elim d (fun e => if boxed then -d e else 0))

private theorem shift_cost (f x d : E → ℝ) (t : ℝ) :
    (∑ e, f e * (x e + t * d e)) = (∑ e, f e * x e) + t * (∑ e, f e * d e) := by
  rw [mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun e _ => by ring

omit [Fintype I] in
private theorem shift_slack (boxed : Bool) (row : I → E → ℝ) (b : I → ℝ)
    (x d : E → ℝ) (t : ℝ) :
    slack boxed row b (fun e => x e + t * d e) =
      fun j => slack boxed row b x j + t * slope boxed row d j := by
  funext j
  rcases j with i | e | e
  · simp only [slack,slope,Sum.elim_inl,shift_cost]
    ring
  · rfl
  · cases boxed <;> simp [slack,slope]
    ring

omit [Fintype I] in
private theorem slack_iff (boxed : Bool) (row : I → E → ℝ) (b : I → ℝ) (x : E → ℝ) :
    (∀ j, 0 ≤ slack boxed row b x j) ↔
      (∀ e, 0 ≤ x e ∧ (boxed = true → x e ≤ 1)) ∧ (∀ i, b i ≤ ∑ e, row i e * x e) := by
  constructor
  · intro h
    refine ⟨fun e => ⟨h (.inr (.inl e)),?_⟩,fun i => sub_nonneg.mp (h (.inl i))⟩
    rintro rfl
    exact sub_nonneg.mp (h (.inr (.inr e)))
  · rintro ⟨he,hi⟩ (i | e | e)
    · exact sub_nonneg.mpr (hi i)
    · exact (he e).1
    · cases boxed
      · exact zero_le_one
      · exact sub_nonneg.mpr ((he e).2 rfl)

private theorem stationary (boxed : Bool) (row : I → E → ℝ) (b : I → ℝ) (x d : E → ℝ)
    (hd : ∀ e ∉ active boxed x, d e = 0)
    (ht : ∀ i ∈ tight row b x, (∑ e, row i e * d e) = 0) :
    ∀ j, slack boxed row b x j = 0 → slope boxed row d j = 0 := by
  rintro (i | e | e) h
  · exact ht i (mem_tight.mpr (sub_eq_zero.mp h))
  · change x e = 0 at h
    exact hd e (by cases boxed <;> simp [active,h])
  · cases boxed
    · rfl
    · have he : x e = 1 := (sub_eq_zero.mp (show 1 - x e = 0 from h)).symm
      change -d e = 0
      rw [hd e (by simp [active,he]),neg_zero]

private theorem improve (boxed : Bool) (row : I → E → ℝ) (b : I → ℝ) (c x : E → ℝ)
    (hc : ∀ e, 0 ≤ c e) (hf : ∀ j, 0 ≤ slack boxed row b x j)
    (h : Submodule.span ℝ
      ((fun i (e : ↥(active boxed x)) => row i e.val) '' (↑(tight row b x) : Set I)) ≠ ⊤) :
    ∃ y : E → ℝ, (∀ j, 0 ≤ slack boxed row b y j) ∧
      (∑ e, c e * y e) ≤ (∑ e, c e * x e) ∧
      (support (slack boxed row b y)).card < (support (slack boxed row b x)).card := by
  obtain ⟨d,hd,ht,hcost,e,he⟩ := direction row b c x hc _ h
  obtain ⟨t,ht',hs,hlt⟩ := first_zero _ _ hf (stationary boxed row b x d hd ht)
    ⟨.inr (.inl e),he⟩
  refine ⟨fun e => x e + t * d e,?_,?_,?_⟩
  · rw [shift_slack]
    exact hs
  · rw [shift_cost]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht'.le hcost)
  · rw [shift_slack]
    exact card_lt_card hlt

private theorem exists_basic (boxed : Bool) (row : I → E → ℝ) (b : I → ℝ) (c x : E → ℝ)
    (hc : ∀ e, 0 ≤ c e) (hx : ∀ e, 0 ≤ x e ∧ (boxed = true → x e ≤ 1))
    (hf : ∀ i, b i ≤ ∑ e, row i e * x e) :
    ∃ y : E → ℝ, (∀ e, 0 ≤ y e ∧ (boxed = true → y e ≤ 1)) ∧
      (∀ i, b i ≤ ∑ e, row i e * y e) ∧
      (∑ e, c e * y e) ≤ (∑ e, c e * x e) ∧
      Submodule.span ℝ
        ((fun i (e : ↥(active boxed y)) => row i e.val) '' (↑(tight row b y) : Set I)) = ⊤ := by
  classical
  have hw : ∃ n : ℕ, ∃ y : E → ℝ, (∀ j, 0 ≤ slack boxed row b y j) ∧
      (∑ e, c e * y e) ≤ (∑ e, c e * x e) ∧ (support (slack boxed row b y)).card = n :=
    ⟨_,x,(slack_iff _ _ _ _).mpr ⟨hx,hf⟩,le_rfl,rfl⟩
  obtain ⟨y,hy,hcost,hk⟩ := Nat.find_spec hw
  obtain ⟨hy',hfy⟩ := (slack_iff _ _ _ _).mp hy
  refine ⟨y,hy',hfy,hcost,?_⟩
  by_contra hn
  obtain ⟨z,hz,hz',hlt⟩ := improve boxed row b c y hc hy hn
  have hle : Nat.find hw ≤ (support (slack boxed row b z)).card :=
    Nat.find_min' hw ⟨z,hz,hz'.trans hcost,rfl⟩
  exact hlt.not_ge (hk.trans_le hle)

/-- The nonnegative orthant version. The coefficients and right-hand
sides of the rows are arbitrary real numbers. -/
theorem exists_spanning_nonneg (row : I → E → ℝ) (b : I → ℝ) (c x : E → ℝ)
    (hc : ∀ e, 0 ≤ c e) (hx : ∀ e, 0 ≤ x e) (hfeas : ∀ i, b i ≤ ∑ e, row i e * x e) :
    ∃ y : E → ℝ, (∀ e, 0 ≤ y e) ∧ (∀ i, b i ≤ ∑ e, row i e * y e) ∧
      (∑ e, c e * y e) ≤ (∑ e, c e * x e) ∧ Spans row b y := by
  obtain ⟨y,hy,hf,hcost,hs⟩ := exists_basic false row b c x hc
    (fun e => ⟨hx e,by simp⟩) hfeas
  exact ⟨y,fun e => (hy e).1,hf,hcost,hs⟩

theorem exists_spanning (row : I → E → ℝ) (b : I → ℝ) (c x : E → ℝ)
    (hc : ∀ e, 0 < c e) (hx : ∀ e, 0 ≤ x e) (hfeas : ∀ i, b i ≤ ∑ e, row i e * x e) :
    ∃ y : E → ℝ, (∀ e, 0 ≤ y e) ∧ (∀ i, b i ≤ ∑ e, row i e * y e) ∧
      (∑ e, c e * y e) ≤ (∑ e, c e * x e) ∧ Spans row b y :=
  exists_spanning_nonneg row b c x (fun e => (hc e).le) hx hfeas

/-- With unit upper bounds, the tight rows span the strictly fractional
coordinates. A coordinate at either bound remains fixed during a step. -/
theorem exists_box_spanning (row : I → E → ℝ) (b : I → ℝ) (c x : E → ℝ)
    (hc : ∀ e, 0 ≤ c e) (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1)
    (hfeas : ∀ i, b i ≤ ∑ e, row i e * x e) :
    ∃ y : E → ℝ, (∀ e, 0 ≤ y e ∧ y e ≤ 1) ∧ (∀ i, b i ≤ ∑ e, row i e * y e) ∧
      (∑ e, c e * y e) ≤ (∑ e, c e * x e) ∧ BoxSpans row b y := by
  obtain ⟨y,hy,hf,hcost,hs⟩ := exists_basic true row b c x hc
    (fun e => ⟨(hx e).1,fun _ => (hx e).2⟩) hfeas
  exact ⟨y,fun e => ⟨(hy e).1,(hy e).2 rfl⟩,hf,hcost,hs⟩

/-- A property closed under proper convex combinations holds throughout
a boxed polyhedron if it holds at all its basic feasible points. -/
theorem box_induction (row : I → E → ℝ) (b : I → ℝ) (P : (E → ℝ) → Prop)
    (mix : ∀ y z, P y → P z → ∀ u v : ℝ, 0 < u → 0 < v → u + v = 1 →
      P (fun e => u * y e + v * z e))
    (base : ∀ y, (∀ e, 0 ≤ y e ∧ y e ≤ 1) → (∀ i, b i ≤ ∑ e, row i e * y e) →
      BoxSpans row b y → P y)
    (x : E → ℝ) (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1) (hf : ∀ i, b i ≤ ∑ e, row i e * x e) :
    P x := by
  classical
  by_contra hn
  have hw : ∃ n : ℕ, ∃ y : E → ℝ, (∀ j, 0 ≤ slack true row b y j) ∧
      ¬P y ∧ (support (slack true row b y)).card = n :=
    ⟨_,x,(slack_iff _ _ _ _).mpr ⟨fun e => ⟨(hx e).1,fun _ => (hx e).2⟩,hf⟩,hn,rfl⟩
  obtain ⟨y,hy,hbad,hk⟩ := Nat.find_spec hw
  obtain ⟨hy',hfy⟩ := (slack_iff _ _ _ _).mp hy
  have hspan : ¬BoxSpans row b y :=
    fun h => hbad (base _ (fun e => ⟨(hy' e).1,(hy' e).2 rfl⟩) hfy h)
  obtain ⟨d,hd,ht,_,e,he⟩ := direction row b (fun _ => 0) y (fun _ => le_rfl) (fractional y) hspan
  have step (z : E → ℝ) (hz : ∀ j, slack true row b y j = 0 → slope true row z j = 0)
      (hneg : ∃ j, slope true row z j < 0) : ∃ t : ℝ, 0 < t ∧ P (fun i => y i + t * z i) := by
    obtain ⟨t,ht',hs,hlt⟩ := first_zero _ _ hy hz hneg
    refine ⟨t,ht',?_⟩
    by_contra h
    rw [← shift_slack] at hlt
    exact (card_lt_card hlt).not_ge (hk.trans_le (Nat.find_min' hw ⟨_,by rw [shift_slack]; exact hs,h,rfl⟩))
  obtain ⟨u,hu,hp⟩ := step d (stationary true row b y d hd ht) ⟨.inr (.inl e),he⟩
  obtain ⟨v,hv,hq⟩ := step (-d) (stationary true row b y (-d)
    (fun i hi => by simp [hd i hi])
    (fun i hi => by simp [sum_neg_distrib,ht i hi]))
    ⟨.inr (.inr e),by change - -d e < 0; rwa [neg_neg]⟩
  have hs := add_pos hv hu
  have h := mix _ _ hp hq (v / (v+u)) (u / (v+u)) (div_pos hv hs) (div_pos hu hs)
    (by rw [← add_div,div_self hs.ne'])
  apply hbad
  convert h using 1
  funext j
  simp only [Pi.neg_apply,div_mul_eq_mul_div,← add_div]
  exact (eq_div_iff hs.ne').mpr (by ring)

end MAP.BasicPoint
