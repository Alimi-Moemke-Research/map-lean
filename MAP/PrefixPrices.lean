/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.TwoPrices
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Half-link prices in a bounded interval

The prefix guarantee can be obtained without sorting. Starting with
all positive-cost half-links, ask for a feasible deletion of at least
one third of the current set, and remove those labels from consideration
at subsequent steps. Each round proposes a separate deletion from the
original support. Keep the single deletion with the largest saving.
The same outcome satisfies every bound indexed by j.
-/

@[expose] public section
namespace MAP.Half

open Finset Cslib.Multigraph

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq F] [DecidableEq E]
    (G : Network V F E) (x c : E → ℝ) {q : ℕ}

/-- The residual set shrinks by a factor at most 2/3. Its cost after
j rounds is at most the initial cardinality times b(2/3)^j. -/
theorem geometric_deletion (hq : 2 ∣ q) (hx : G.UniformLP q x) (hh : HalfIntegral x)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (S : Finset E) (hs : S ⊆ halves x) (hc : ∀ e ∈ S, a ≤ c e ∧ c e ≤ b) :
    ∃ D : Finset E, D ⊆ S ∧ G.UniformFeasible q (ones x ∪ (halves x \ D)) ∧
      a * S.card ≤ 3 * ∑ e ∈ D, c e ∧
      ∀ j : ℕ, (∑ e ∈ S, c e) ≤ j * (∑ e ∈ D, c e) + b * (2/3)^j * S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain ⟨R,hr,hcard,hf⟩ := discard_from G x hq hx hh S hs
    by_cases h : S.Nonempty
    · have hne : R.Nonempty := by
        have hpos := card_pos.mpr h
        exact card_pos.mp (by omega)
      obtain ⟨T,ht,hft,_,htail⟩ := ih (S \ R) (sdiff_ssubset hr hne) (sdiff_subset.trans hs)
        (fun e he => hc e (sdiff_subset he))
      obtain ⟨D,hd,hfd,h₁,h₂⟩ : ∃ D : Finset E, D ⊆ S ∧
          G.UniformFeasible q (ones x ∪ (halves x \ D)) ∧
          (∑ e ∈ R, c e) ≤ ∑ e ∈ D, c e ∧ (∑ e ∈ T, c e) ≤ ∑ e ∈ D, c e := by
        rcases le_total (∑ e ∈ R, c e) (∑ e ∈ T, c e) with hrt | htr
        · exact ⟨T,ht.trans sdiff_subset,hft,hrt,le_rfl⟩
        · exact ⟨R,hr,hf,le_rfl,htr⟩
      refine ⟨D,hd,hfd,?_,?_⟩
      · have hm : a * R.card ≤ ∑ e ∈ R, c e := by
          simpa only [sum_const,nsmul_eq_mul,mul_comm] using
            (sum_le_sum (s := R) fun e he => (hc e (hr he)).1)
        have hn : (S.card : ℝ) ≤ 3 * (R.card : ℝ) := by exact_mod_cast hcard
        linarith only [hm,h₁,mul_le_mul_of_nonneg_left hn ha]
      intro j
      cases j with
      | zero =>
        simpa only [Nat.cast_zero,pow_zero,zero_mul,mul_zero,zero_add,mul_one,sum_const,nsmul_eq_mul,
          mul_comm] using (sum_le_sum (s := S) fun e he => (hc e he).2)
      | succ j =>
        have hred : ((S \ R).card : ℝ) ≤ 2/3 * S.card := by
          have hr' : 3 * (S \ R).card ≤ 2 * S.card := by
            rw [card_sdiff_of_subset hr]
            omega
          have hn : 3 * ((S \ R).card : ℝ) ≤ 2 * (S.card : ℝ) := by exact_mod_cast hr'
          linarith only [hn]
        have h₃ := mul_le_mul_of_nonneg_left hred
          (mul_nonneg hb (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2/3) j))
        have h₄ := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) j)
        rw [← sum_sdiff hr,Nat.cast_succ,pow_succ]
        linarith only [htail j,h₁,h₃,h₄]
    · have hs0 := not_nonempty_iff_eq_empty.mp h
      have hr0 : R = ∅ := by simpa [hs0] using hr
      refine ⟨R,hr,hf,?_,?_⟩ <;> simp [hr0,hs0]

omit [DecidableEq F] in
/-- Zero-price links, even at value zero, may be included without charge. -/
theorem include_zeros {Q : Finset E} (hf : G.UniformFeasible q Q) :
    ∃ P : Finset E, G.UniformFeasible q P ∧ (∀ e, c e = 0 → e ∈ P) ∧
      (∑ e ∈ P, c e) = ∑ e ∈ Q, c e := by
  let Z := univ.filter fun e => c e = 0
  refine ⟨Q ∪ Z,?_,fun e he => mem_union_right _ (mem_filter.mpr ⟨mem_univ _,he⟩),?_⟩
  · intro S hS
    exact (hf S hS).trans (Nat.add_le_add_left
      (card_le_card (inter_subset_inter_left subset_union_left)) _)
  · symm
    exact sum_subset subset_union_left fun e he hn =>
      (mem_filter.mp ((mem_union.mp he).resolve_left hn)).2

/-- All positive half-link costs are in [a, Ra]. The same feasible set P
works for every j. Costs on entries of value one are carried unchanged. -/
theorem prefix_prices (hq : 2 ∣ q) (hx : G.UniformLP q x) (hh : HalfIntegral x)
    {a R : ℝ} (ha : 0 < a) (hr : 1 ≤ R)
    (hc : ∀ e ∈ halves x, c e = 0 ∨ (a ≤ c e ∧ c e ≤ R * a)) :
    ∃ P : Finset E, G.UniformFeasible q P ∧ (∀ e, c e = 0 → e ∈ P) ∧
      ∀ j : ℕ, (∑ e ∈ halves x, c e) ≤ (j + 3 * R * (2/3)^j) *
        ((∑ e ∈ ones x, c e) + (∑ e ∈ halves x, c e) - ∑ e ∈ P, c e) := by
  let S := (halves x).filter fun e => c e ≠ 0
  have hs : S ⊆ halves x := filter_subset _ _
  have hprice : ∀ e ∈ S, a ≤ c e ∧ c e ≤ R * a := fun e he =>
    (hc e (hs he)).resolve_left (mem_filter.mp he).2
  have hr0 := zero_le_one.trans hr
  obtain ⟨D,hd,hf,hmin,hstep⟩ :=
    geometric_deletion G x c hq hx hh ha.le (mul_nonneg hr0 ha.le) S hs hprice
  obtain ⟨P,hfp,hz,hcost⟩ := include_zeros G c hf
  have hsum : (∑ e ∈ S, c e) = ∑ e ∈ halves x, c e := by
    refine sum_subset hs fun e he hn => ?_
    by_contra h
    exact hn (mem_filter.mpr ⟨he,h⟩)
  have hdis : Disjoint (ones x) (halves x \ D) := by
    refine disjoint_left.mpr fun e he he' => ?_
    have h := (mem_ones x).mp he
    have h' := (mem_halves x).mp (mem_sdiff.mp he').1
    linarith only [h,h']
  rw [sum_union hdis,sum_sdiff_eq_sub (hd.trans hs)] at hcost
  have hsave : (∑ e ∈ ones x, c e) + (∑ e ∈ halves x, c e) -
      (∑ e ∈ P, c e) = ∑ e ∈ D, c e := by linarith only [hcost]
  refine ⟨P,hfp,hz,fun j => ?_⟩
  rw [hsave,← hsum]
  have h := mul_le_mul_of_nonneg_left hmin
    (mul_nonneg hr0 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2/3) j))
  linarith only [h,hstep j]

/-- At price ratio two, the choice j = 2 gives the factor 11/7.
The half-links may have any positive price between a and 2a, or cost zero. -/
theorem interval_two_factor (hq : 2 ∣ q) (hx : G.UniformLP q x) (hh : HalfIntegral x)
    {a : ℝ} (ha : 0 < a) (hu : ∀ e ∈ ones x, 0 ≤ c e)
    (hc : ∀ e ∈ halves x, c e = 0 ∨ (a ≤ c e ∧ c e ≤ 2 * a)) :
    ∃ P : Finset E, G.UniformFeasible q P ∧ (∀ e, c e = 0 → e ∈ P) ∧
      (∑ e ∈ P, c e) ≤ 11/7 * ∑ e, c e * x e := by
  obtain ⟨P,hf,hz,hs⟩ := prefix_prices G x c hq hx hh ha (by norm_num) hc
  have hw : (∑ e, c e * x e) =
      (∑ e ∈ ones x, c e) + (∑ e ∈ halves x, c e) / 2 := by
    unfold ones halves
    rw [sum_filter,sum_filter,div_eq_mul_inv,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    rcases hh e with h|h|h <;> norm_num [h]
  refine ⟨P,hf,hz,?_⟩
  have h := hs 2
  rw [Nat.cast_ofNat] at h
  linarith only [hw,h,sum_nonneg hu]

/-- For the two endpoints alone the two-threshold estimate is stronger.
Allow zero prices as well by fixing those links in advance. -/
theorem two_positive_prices (hq : 2 ∣ q) (hx : G.UniformLP q x) (hh : HalfIntegral x)
    {a b : ℝ} (ha : 0 < a) (hle : a ≤ b)
    (hc : ∀ e ∈ halves x, c e = 0 ∨ c e = a ∨ c e = b) :
    ∃ P : Finset E, G.UniformFeasible q P ∧ (∀ e, c e = 0 → e ∈ P) ∧
      (∑ e ∈ P, c e) ≤ (∑ e ∈ ones x, c e) +
        (5*b - 3*a) / (3*(2*b-a)) * ∑ e ∈ halves x, c e := by
  let y (e : E) := if c e = 0 then (1 : ℝ) else x e
  have hy : G.UniformLP q y := by
    constructor
    · intro e
      unfold y
      split
      · exact ⟨zero_le_one,le_rfl⟩
      · exact hx.1 e
    · intro T ht
      refine (hx.2 T ht).trans (add_le_add le_rfl (sum_le_sum fun e _ => ?_))
      unfold y
      split
      · exact (hx.1 e).2
      · exact le_rfl
  have hhy : HalfIntegral y := by
    intro e
    unfold y
    split
    · exact .inr (.inr rfl)
    · exact hh e
  have hprice (e : E) (he : e ∈ halves y) : c e = a ∨ c e = b := by
    by_cases hz : c e = 0
    · norm_num [y,hz] at he
    · exact (hc e (by simpa [y,hz] using he)).resolve_left hz
  have heq (r : ℝ) :
      (∑ e ∈ univ.filter (fun e => y e = r), c e) =
      (∑ e ∈ univ.filter (fun e => x e = r), c e) := by
    rw [sum_filter,sum_filter]
    refine sum_congr rfl fun e _ => ?_
    by_cases hz : c e = 0 <;> simp [y,hz]
  obtain ⟨Q,hf,hb⟩ := two_prices G y c hq hy hhy ha.le hle hprice
  obtain ⟨P,hfp,hz,hcost⟩ := include_zeros G c hf
  unfold ones halves at hb ⊢
  rw [heq,heq] at hb
  refine ⟨P,hfp,hz,?_⟩
  rw [hcost,← sub_le_iff_le_add',div_mul_eq_mul_div,le_div_iff₀ (by linarith only [ha,hle])]
  linarith only [hb]

end MAP.Half
