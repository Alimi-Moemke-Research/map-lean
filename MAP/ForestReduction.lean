/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.ForestRoots
public import MAP.PositiveSupport
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Reduction to a matching and restoration

The support of a boxed vector determines which degree-two vertices can
be suppressed. Contracting to a matching and lifting its solution costs
one repair per dropped label, less one for each suppressed vertex.
-/

@[expose] public section
namespace MAP.Forest

open Finset MAP.Contraction MAP.Network MAP.BasicPoint

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq E] {G : Network V F E}

/-- Endpoints that can require an extra repair if the link is kept. -/
def thinEnds (G : Network V F E) (e : E) : Finset V :=
  univ.filter fun v => degree G v = 2 ∧ v ∈ G.paid e

private theorem matching_reduction (h : IsForest G) (n : 2 ≤ Fintype.card V)
    {y : E → ℝ} (hy : G.LPFeasible y)
    (C : Finset V) (hc : ∀ v ∈ C, degree G v = 2)
    (hn : ∀ v ∈ C, ∀ e, v ∉ G.paid e) :
    ∃ Q : Finset E, G.Feasible Q ∧
      (Q.card : ℝ) + C.card ≤ 3 / 2 * ∑ e, y e + 2 * branching G +
        (univ.filter fun v => degree G v = 2).card := by
  classical
  obtain ⟨W,_,q,hq⟩ := h.rootMap
  have hp := G.lpFeasible_contract q hq.surjective hy
  have full : ∀ {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
      [DecidableEq V] [DecidableEq E] {H : Network V F E}
      {x : E → ℝ}, H.LPFeasible x → H.Feasible univ := by
    intro V F E _ _ _ _ _ H x hx S hs
    rw [inter_univ]
    exact (H.support_feasible hx S hs).trans
      (Nat.add_le_add (Nat.le_refl _) (card_le_card inter_subset_left))
  have hi : (G.contract q).IsInstance := ⟨hq.order n,hq.matching,full hp⟩
  obtain ⟨P,hP,hcost⟩ := (G.contract q).three_halves hi
  obtain ⟨Q,hQ,hb⟩ := peel h (full hy) hq.one_kept (hq.protected_lift hP) C hc hn
  rw [card_map] at hb
  have hb' : (Q.card : ℝ) + C.card ≤ P.card + (RootMap.dropped G q).card := by
    exact_mod_cast hb
  have hd : ((RootMap.dropped G q).card : ℝ) ≤
      2 * branching G + (univ.filter fun v => degree G v = 2).card := by
    exact_mod_cast hq.dropped_bound h
  exact ⟨Q,hQ,by
    linarith only [hb',hd,hcost _ hp,sum_project_le G.paid q (fun e => (hy.1 e).1)]⟩

/-- The extra cost is charged only for branching and for the endpoints of
positive copies that retain a degree-two vertex. -/
theorem IsForest.reduce (h : IsForest G) (n : 2 ≤ Fintype.card V)
    {y : E → ℝ} (hy : G.LPFeasible y)
    (m : E → ℕ) (hm : ∀ e, 0 < y e → 0 < m e) :
    ∃ Q : Finset E, G.Feasible Q ∧
      (Q.card : ℝ) ≤ 3 / 2 * ∑ e, y e + 2 * branching G +
        ∑ e, ((thinEnds G e).card : ℝ) * m e := by
  let L := support y
  let H := G.restrictPaid L
  let D := univ.filter fun v => degree G v = 2
  let A := L.biUnion (thinEnds G)
  have ha : A ⊆ D := by
    intro v hv
    obtain ⟨e,_,he⟩ := mem_biUnion.mp hv
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2.1⟩
  have hn : ∀ v ∈ D \ A, ∀ e, v ∉ H.paid e := by
    intro v hv e he
    obtain ⟨hvD,hvA⟩ := mem_sdiff.mp hv
    exact hvA (mem_biUnion.mpr ⟨e.val,e.property,
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hvD).2,he⟩⟩)
  have hf : IsForest H := h
  have hs : support y ⊆ L := Subset.rfl
  obtain ⟨P,hP,hcost⟩ := matching_reduction hf n (G.restrictPaid_lpFeasible L hy hs)
    (D \ A) (fun v hv => (mem_filter.mp (mem_sdiff.mp hv).1).2) hn
  change (P.card : ℝ) + (D \ A).card ≤
    3 / 2 * (∑ e : ↥L, y e.val) + 2 * branching G + D.card at hcost
  rw [restrictPaid_total L (fun e => (hy.1 e).1) hs] at hcost
  have hb : A.card ≤ ∑ e, (thinEnds G e).card * m e := by
    refine card_biUnion_le.trans (le_trans ?_
      (sum_le_sum_of_subset (subset_univ L)))
    refine sum_le_sum fun e he => ?_
    exact Nat.le_mul_of_pos_right _ (hm e (mem_support.mp he))
  have hb' : (A.card : ℝ) ≤ ∑ e, ((thinEnds G e).card : ℝ) * m e := by
    exact_mod_cast hb
  have he : ((D \ A).card : ℝ) + A.card = D.card := by
    exact_mod_cast card_sdiff_add_card_eq_card ha
  refine ⟨P.map (paidInclusion L),(G.restrictPaid_feasible L P).mp hP,?_⟩
  rw [card_map]
  linarith only [he,hb',hcost]

end MAP.Forest
