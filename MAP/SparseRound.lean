/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.SparseRoundAux
public import MAP.SparseCore
public import MAP.HalfBound
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Appendix D. The two residual rounding steps

Triple copies of fixed edges enforce demand three without explicitly
contracting their components. After hitting designated cuts, two copies
of every fixed edge and two optional copies per remaining small link
suffice for demand four.
-/

@[expose] public section
namespace MAP.Sparse

open Finset Cslib.Multigraph Cslib.WeightedCut

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq F] [DecidableEq E]
    (G : Network V F E) (x : E → ℝ) (t : ℝ)

omit [DecidableEq E] [Fintype E] in
private theorem sum_scale (U : Finset E) :
    (∑ e ∈ U, x e / t) = (∑ e ∈ U, x e) / t := by
  simp only [div_eq_mul_inv,← sum_mul]

omit [DecidableEq E] in
theorem small_box (ht : 0 < t) (e : E) (he : e ∈ small x t) :
    0 ≤ x e / t ∧ x e / t ≤ 1 := by
  obtain ⟨hl,hu⟩ := (mem_filter.mp he).2
  exact ⟨(div_pos hl ht).le,(div_le_one ht).mpr hu.le⟩

omit [DecidableEq F] in
/-- Fixed links contribute at most one each. Of the remaining links,
medium ones contribute at most 1-t and small ones their original mass. -/
private theorem split_cut (hx : G.LPFeasible x) (ht' : t ≤ 1 / 4) (A Z : Finset E)
    (S : Finset V) (hs : IsNonTrivialCut S) :
    (2 : ℝ) ≤ (↑((edgeCut G.free S).card +
      (edgeCut G.paid S ∩ (large x t ∪ A ∪ Z)).card) : ℝ) +
      (↑(edgeCut G.paid S ∩ (medium x t \ Z)).card : ℝ) * (1 - t) +
      ∑ e ∈ edgeCut G.paid S ∩ (small x t \ A), x e := by
  have he (e : E) : x e ≤
      (if e ∈ large x t ∪ A ∪ Z then (1 : ℝ) else 0) +
      (if e ∈ medium x t \ Z then 1 - t else 0) +
      (if e ∈ small x t \ A then x e else 0) := by
    have hu : 0 ≤ (if e ∈ small x t \ A then x e else 0) := by
      split
      · exact (hx.1 e).1
      · exact le_rfl
    have hm : 0 ≤ (if e ∈ medium x t \ Z then 1 - t else 0) := by
      split <;> linarith
    by_cases h : e ∈ large x t ∪ A ∪ Z
    · rw [ite_eq_left h]
      linarith only [hu,hm,(hx.1 e).2]
    rw [ite_eq_right h]
    simp only [mem_union,not_or] at h
    have hlt : x e < 1 - t := lt_of_not_ge fun hl =>
      h.1.1 (mem_filter.mpr ⟨mem_univ _,hl⟩)
    by_cases h₁ : t ≤ x e
    · have h₂ : e ∈ medium x t \ Z :=
        mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,h₁,hlt⟩,h.2⟩
      rw [ite_eq_left h₂]
      linarith only [hlt,hu]
    rcases (hx.1 e).1.eq_or_lt with hz | hp
    · linarith only [hz,hm,hu]
    have h₂ : e ∈ small x t \ A :=
      mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,hp,lt_of_not_ge h₁⟩,h.1.2⟩
    rw [ite_eq_left h₂]
    linarith only [hm]
  have hu := sum_le_sum (s := edgeCut G.paid S) fun e _ => he e
  rw [sum_add_distrib,sum_add_distrib,sum_ite_mem _ _ (fun _ => (1 : ℝ)),
    sum_ite_mem _ _ (fun _ => 1 - t),sum_ite_mem] at hu
  simp only [sum_const,nsmul_eq_mul,mul_one] at hu
  rw [Nat.cast_add]
  linarith only [hx.2 S hs,hu]

private theorem three_numeric {t r : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 4)
    (hr : 0 ≤ r) (f m : ℕ) (hl : (2 : ℝ) ≤ f + m * (1 - t) + r) :
    (3 : ℝ) ≤ (↑(3 * f + m) : ℝ) + 1 * (r / t) := by
  rw [one_mul,← sub_le_iff_le_add',le_div_iff₀ ht]
  by_cases hn : 3 ≤ 3 * f + m
  · have hh : (3 : ℝ) ≤ (↑(3 * f + m) : ℝ) := by exact_mod_cast hn
    exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh) ht.le).trans hr
  have hf : f = 0 := by omega
  have hm : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  rcases hm with rfl | rfl | rfl <;> subst f <;> norm_num at hl ⊢ <;> linarith

omit [DecidableEq F] in
theorem three_cut (hx : G.LPFeasible x) (ht : 0 < t) (ht' : t ≤ 1 / 4)
    (S : Finset V) (hs : IsNonTrivialCut S) :
    (↑(3 : ℕ) : ℝ) ≤ (↑(3 * ((edgeCut G.free S).card +
      (edgeCut G.paid S ∩ large x t).card) + (edgeCut G.paid S ∩ medium x t).card) : ℝ) +
      (↑(1 : ℕ) : ℝ) * ∑ e ∈ edgeCut G.paid S ∩ small x t, x e / t := by
  have hu := split_cut G x t hx ht' ∅ ∅ S hs
  simp only [union_empty,sdiff_empty] at hu
  rw [Nat.cast_ofNat,Nat.cast_one,sum_scale]
  exact three_numeric ht ht' (sum_nonneg fun e _ => (hx.1 e).1) _ _ hu

omit [DecidableEq F] in
theorem atThree_of_cut (A : Finset E)
    (hcut : ∀ S, IsNonTrivialCut S →
      3 ≤ 3 * ((edgeCut G.free S).card + (edgeCut G.paid S ∩ large x t).card) +
        (edgeCut G.paid S ∩ medium x t).card + 1 * (edgeCut G.paid S ∩ A).card) :
    AtThree G x t A := by
  intro S hs hf
  have hu := hcut S hs
  rw [fixed] at hf
  have hl := card_le_card (inter_subset_inter_left (s := edgeCut G.paid S)
    (show large x t ⊆ large x t ∪ A from subset_union_left))
  have hr := card_le_card (inter_subset_inter_left (s := edgeCut G.paid S)
    (show A ⊆ large x t ∪ A from subset_union_right))
  unfold boundary
  omega

/-- The first purchase makes every cut missing the fixed labels meet at
least three medium labels. -/
theorem get_three (hj : Residual.Jain 3) (G : Network V F E) (x : E → ℝ) (t : ℝ)
    (hx : G.LPFeasible x) (ht : 0 < t) (ht' : t ≤ 1 / 4) :
    ∃ A ⊆ small x t, AtThree G x t A ∧ (A.card : ℝ) ≤ 2 * weight x t := by
  obtain ⟨A,ha,hc,hcut⟩ :=
    supplement G 1 3 (large x t) (medium x t) (small x t) hj (fun e => x e / t)
      (small_box x t ht) (three_cut G x t hx ht ht')
  refine ⟨A,ha,?_,by simpa only [Nat.cast_one,mul_one,weight] using hc⟩
  exact atThree_of_cut G x t A hcut

private theorem four_numeric {t r : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 4)
    (hr : 0 ≤ r) (f m : ℕ) (hl : (2 : ℝ) ≤ f + m * (1 - t) + r)
    (h3 : f = 0 → 3 ≤ m) (hh : f = 0 → m = 3 → t / 2 ≤ r) :
    (4 : ℝ) ≤ (↑(2 * f + m) : ℝ) + 2 * (r / t) := by
  rw [← mul_div_assoc,← sub_le_iff_le_add',le_div_iff₀ ht]
  by_cases hn : 4 ≤ 2 * f + m
  · have h : (4 : ℝ) ≤ (↑(2 * f + m) : ℝ) := by exact_mod_cast hn
    exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) ht.le).trans (by linarith)
  have he : (f = 0 ∧ m = 3) ∨ (f = 1 ∧ m = 0) ∨ (f = 1 ∧ m = 1) := by omega
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have h := hh rfl rfl
    norm_num
    linarith
  · norm_num at hl ⊢
    linarith
  · norm_num at hl ⊢
    linarith

omit [DecidableEq F] in
theorem four_cut (hx : G.LPFeasible x) (ht : 0 < t) (ht' : t ≤ 1 / 4)
    {A Z : Finset E} (h3 : AtThree G x t A)
    (hhit : ∀ S, Designated G x t A S → (boundary G x t S ∩ Z).Nonempty)
    (S : Finset V) (hs : IsNonTrivialCut S) :
    (↑(4 : ℕ) : ℝ) ≤ (↑(2 * ((edgeCut G.free S).card +
      (edgeCut G.paid S ∩ (large x t ∪ A ∪ Z)).card) +
      (edgeCut G.paid S ∩ (medium x t \ Z)).card) : ℝ) +
      (↑(2 : ℕ) : ℝ) * ∑ e ∈ edgeCut G.paid S ∩ (small x t \ A), x e / t := by
  let L := edgeCut G.paid S
  let f := (edgeCut G.free S).card + (L ∩ (large x t ∪ A ∪ Z)).card
  have zero (hf : f = 0) : fixed G x t A S = 0 ∧ L ∩ Z = ∅ ∧ L ∩ A = ∅ := by
    obtain ⟨hg,hl⟩ := Nat.add_eq_zero_iff.mp hf
    have hn (U : Finset E) (hu : U ⊆ large x t ∪ A ∪ Z) : L ∩ U = ∅ := by
      apply card_eq_zero.mp
      exact Nat.eq_zero_of_le_zero ((card_le_card (inter_subset_inter_left (s := L) hu)).trans_eq hl)
    rw [fixed,hg]
    exact ⟨by rw [show L ∩ (large x t ∪ A) = ∅ from hn _ subset_union_left]; rfl,
      hn _ subset_union_right,hn _ (subset_union_right.trans subset_union_left)⟩
  have omitSet (U B : Finset E) (he : L ∩ B = ∅) : L ∩ (U \ B) = L ∩ U := by
    ext e
    simp only [mem_inter,mem_sdiff]
    have hd (h : e ∈ L) := disjoint_left.mp (disjoint_iff_inter_eq_empty.mpr he) h
    exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,hd h.1⟩⟩
  rw [Nat.cast_ofNat,Nat.cast_ofNat,sum_scale]
  refine four_numeric ht ht' (sum_nonneg fun e _ => (hx.1 e).1) _ _
    (split_cut G x t hx ht' A Z S hs) ?_ ?_
  · intro hf
    obtain ⟨hfixed,hz,_⟩ := zero hf
    rw [omitSet _ _ hz]
    exact h3 S hs hfixed
  · intro hf hm
    obtain ⟨hfixed,hz,ha⟩ := zero hf
    rw [omitSet _ _ hz] at hm
    rw [omitSet _ _ ha]
    by_contra! hlt
    obtain ⟨e,he⟩ := hhit S ⟨hs,hfixed,hm,hlt⟩
    exact notMem_empty e (hz ▸ (show e ∈ L ∩ Z from
      mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp he).1).1,(mem_inter.mp he).2⟩))

/-- Fixed labels cost one each and medium labels cost two thirds each
after applying the half-integral bound. -/
theorem finish_half (T M : Finset E) (hd : Disjoint T M)
    (hcut : ∀ S, IsNonTrivialCut S →
      4 ≤ 2 * ((edgeCut G.free S).card + (edgeCut G.paid S ∩ T).card) +
        (edgeCut G.paid S ∩ M).card) :
    ∃ Q : Finset E, G.Feasible Q ∧ (Q.card : ℝ) ≤ T.card + 2 / 3 * M.card := by
  let z (e : E) := (if e ∈ T then (1 : ℝ) else 0) + (if e ∈ M then 1 / 2 else 0)
  have hz (e : E) : (z e = 0 ∨ z e = 1 / 2 ∨ z e = 1) ∧
      (z e = 1 ↔ e ∈ T) ∧ (z e = 1 / 2 ↔ e ∈ M) := by
    by_cases h : e ∈ T
    · norm_num [z,h,disjoint_left.mp hd h]
    by_cases h' : e ∈ M <;> norm_num [z,h,h']
  have hh : Half.HalfIntegral z := fun e => (hz e).1
  have he : G.LPFeasible z := by
    constructor
    · intro e
      rcases hh e with h | h | h <;> norm_num [h]
    intro S hS
    have hc : (4 : ℝ) ≤ 2 * ((edgeCut G.free S).card + ((edgeCut G.paid S ∩ T).card : ℝ)) +
        (edgeCut G.paid S ∩ M).card := by exact_mod_cast hcut S hS
    unfold z
    rw [sum_add_distrib,sum_ite_mem _ T (fun _ => (1 : ℝ)),
      sum_ite_mem _ M (fun _ => (1 : ℝ) / 2),sum_const,sum_const]
    simp only [nsmul_eq_mul]
    linarith only [hc]
  obtain ⟨Q,hq,_,hc⟩ := Half.half_integral_bound G z he hh
  have ho : Half.ones z = T := by ext e; rw [Half.mem_ones,(hz e).2.1]
  have hm : Half.halves z = M := by ext e; rw [Half.mem_halves,(hz e).2.2]
  rw [Half.sum_values z hh,ho,hm] at hc
  exact ⟨Q,hq,by linarith only [hc]⟩

/-- A hitting set for the designated three-edge cuts suffices to reach
four and then to round on the original labels. -/
theorem get_four (hj : Residual.Jain 4) (G : Network V F E) (x : E → ℝ) (t : ℝ)
    (hx : G.LPFeasible x) (ht : 0 < t) (ht' : t ≤ 1 / 4) {A Z : Finset E}
    (ha : A ⊆ small x t) (h3 : AtThree G x t A)
    (hcost : (A.card : ℝ) ≤ 2 * weight x t) (hz : Z ⊆ medium x t)
    (hhit : ∀ S, Designated G x t A S → (boundary G x t S ∩ Z).Nonempty) :
    ∃ Q : Finset E, G.Feasible Q ∧
      (Q.card : ℝ) ≤ (large x t).card + 2 / 3 * (medium x t).card +
        (Z.card : ℝ) / 3 + 6 * weight x t := by
  let T := large x t ∪ A ∪ Z
  let M := medium x t \ Z
  let U := small x t \ A
  obtain ⟨R,hr,hc,hcut⟩ :=
    supplement G 2 2 T M U hj (fun e => x e / t)
      (fun e he => small_box x t ht e (mem_sdiff.mp he).1)
      (four_cut G x t hx ht ht' h3 hhit)
  have hl : Disjoint (large x t) (medium x t) := by
    refine disjoint_left.mpr fun e he hm => ?_
    exact (mem_filter.mp hm).2.2.not_ge (mem_filter.mp he).2
  have hs : Disjoint (small x t) (medium x t) := by
    refine disjoint_left.mpr fun e he hm => ?_
    exact (mem_filter.mp he).2.2.not_ge (mem_filter.mp hm).2.1
  have hru : R ⊆ small x t := hr.trans sdiff_subset
  have hrt : Disjoint T R := by
    refine disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨?_,?_⟩,
      hs.symm.mono hz hru⟩
    · refine disjoint_left.mpr fun e he her => ?_
      have h₁ := (mem_filter.mp he).2
      have h₂ := (mem_filter.mp (hru her)).2.2
      linarith
    · exact disjoint_left.mpr fun e he her => (mem_sdiff.mp (hr her)).2 he
  have hd : Disjoint (T ∪ R) M :=
    disjoint_union_left.mpr ⟨disjoint_union_left.mpr
      ⟨disjoint_union_left.mpr ⟨hl.mono_right sdiff_subset,
        hs.mono ha sdiff_subset⟩,disjoint_sdiff_self_right⟩,
      hs.mono hru sdiff_subset⟩
  have he (S : Finset V) (hS : IsNonTrivialCut S) :
      4 ≤ 2 * ((edgeCut G.free S).card + (edgeCut G.paid S ∩ (T ∪ R)).card) +
        (edgeCut G.paid S ∩ M).card := by
    rw [inter_union_distrib_left,card_union_of_disjoint
      (hrt.mono inter_subset_right inter_subset_right)]
    have := hcut S hS
    omega
  obtain ⟨Q,hq,hb⟩ := finish_half G (T ∪ R) M hd he
  have hw : (∑ e ∈ U, x e / t) ≤ weight x t :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset
      (fun e h _ => (small_box x t ht e h).1)
  have hn : (M.card : ℝ) + Z.card = (medium x t).card := by
    exact_mod_cast card_sdiff_add_card_eq_card hz
  have htcard : ((T ∪ R).card : ℝ) ≤
      (large x t).card + (A.card : ℝ) + Z.card + R.card := by
    have hu := card_union_le (large x t) A
    have hv := card_union_le (large x t ∪ A) Z
    have hf := card_union_le T R
    exact_mod_cast hf.trans (Nat.add_le_add_right
      (hv.trans (Nat.add_le_add_right hu _)) _)
  norm_num at hc
  exact ⟨Q,hq,by linarith only [hb,hc,hw,hn,htcard,hcost]⟩

end MAP.Sparse
