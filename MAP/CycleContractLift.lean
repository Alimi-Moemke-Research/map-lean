/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.CycleContract
public import MAP.Repair
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Lifting a solution after simultaneous contraction

On a deficient cut avoiding all allowed bridge labels the local
purchases force each selected part to lie on one side. The quotient
solution therefore rules out such a deficiency. Repairing the remaining
cuts costs at most one label per allowed bridge.
-/

@[expose] public section
namespace MAP.CycleJoin

open Finset MAP.Contraction Cslib.Multigraph Cslib.WeightedCut

variable {C V F E : Type} [DecidableEq C] [DecidableEq V] [DecidableEq F] [DecidableEq E]
    [Fintype V] [Fintype F] [Fintype E]
    (G : Network V F E) (S : Finset C) (D : C → Finset V)
    (P : C → Finset E) (B : C → Finset F)

theorem simultaneous_protected
    (hp : ∀ i ∈ S, ∀ T : Finset V,
      (edgeCut G.free T).card + (edgeCut G.paid T ∩ P i).card < 2 →
      Disjoint (edgeCut G.free T) (B i) →
      ∀ u ∈ D i, ∀ v ∈ D i, u ∈ T ↔ v ∈ T)
    {Q' : Finset (Live G.paid (collapse S D))}
    (hq : (G.contract (collapse S D)).Feasible Q') :
    G.Protected (S.biUnion P ∪ Q'.map (original G.paid (collapse S D))) (S.biUnion B) := by
  intro T ht
  let q := collapse S D
  let Q := S.biUnion P ∪ Q'.map (original G.paid q)
  by_cases hh : 2 ≤ (edgeCut G.free T).card + (edgeCut G.paid T ∩ Q).card
  · exact Or.inl hh
  right
  by_contra hb
  have he : lift q (T.image q) = T := by
    apply lift_collapse_image S D
    intro i hi
    have hs : P i ⊆ Q := by
      intro e he
      exact mem_union.mpr (Or.inl (mem_biUnion.mpr ⟨i,hi,he⟩))
    apply hp i hi T
    · exact lt_of_le_of_lt (Nat.add_le_add_left
        (card_le_card (inter_subset_inter_left hs)) _) (lt_of_not_ge hh)
    · exact disjoint_left.mpr fun f hf hf' => hb ⟨f,mem_biUnion.mpr ⟨i,hi,hf'⟩,hf⟩
  have hs : IsNonTrivialCut (T.image q) := by
    refine ⟨ht.1.image q,fun h => ht.2 ?_⟩
    rw [← he,h]
    simp [lift]
  have hq' := hq (T.image q) hs
  have hr : retain G.paid q (Q'.map (original G.paid q)) = Q' := by
    ext i
    rw [retain,mem_filter,and_iff_right (mem_univ _)]
    exact mem_map' (original G.paid q)
  change 2 ≤ (edgeCut (project G.free q) (T.image q)).card +
    (edgeCut (project G.paid q) (T.image q) ∩ Q').card at hq'
  rw [← hr,card_edgeCut,card_edgeCut_retain,he] at hq'
  exact hh (hq'.trans (Nat.add_le_add_left
    (card_le_card (inter_subset_inter_left subset_union_right)) _))

theorem simultaneous_lift (hfull : G.Feasible univ)
    (hp : ∀ i ∈ S, ∀ T : Finset V,
      (edgeCut G.free T).card + (edgeCut G.paid T ∩ P i).card < 2 →
      Disjoint (edgeCut G.free T) (B i) →
      ∀ u ∈ D i, ∀ v ∈ D i, u ∈ T ↔ v ∈ T)
    {Q' : Finset (Live G.paid (collapse S D))}
    (hq : (G.contract (collapse S D)).Feasible Q') :
    ∃ Q : Finset E, G.Feasible Q ∧ Q.card ≤ Q'.card + ∑ i ∈ S, ((P i).card + (B i).card) := by
  obtain ⟨Q,_,hc,hf⟩ := G.repair hfull (simultaneous_protected G S D P B hp hq)
  refine ⟨Q,hf,?_⟩
  have h := le_trans hc (Nat.add_le_add (card_union_le _ _) card_biUnion_le)
  have he : (S.biUnion P).card ≤ ∑ i ∈ S, (P i).card := card_biUnion_le
  rw [card_map] at h
  rw [sum_add_distrib]
  omega

end MAP.CycleJoin
