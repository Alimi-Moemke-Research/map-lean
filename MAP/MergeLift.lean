/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Merge
public import MAP.Protection

/-!
# Lifting a solution after a block contraction

If a cut is still deficient after the first purchase, the cut is
constant on the merged blocks. Its image is therefore a nontrivial
cut of the contracted instance, with the same crossing labels.
-/

@[expose] public section
namespace MAP.Network

open Finset MAP.Contraction Cslib.Multigraph Cslib.WeightedCut

variable {V F E : Type} [Fintype F] [Fintype V] [DecidableEq V] [DecidableEq F]
    (G : Network V F E) (hm : G.FreeMatching) (C : Finset G.Block)

theorem lift_merge_image {T : Finset V}
    (h : ∀ x y, G.blockOf hm x ∈ C → G.blockOf hm y ∈ C → (x ∈ T ↔ y ∈ T)) :
    lift (G.merge hm C) (T.image (G.merge hm C)) = T := by
  ext v
  rw [mem_lift]
  refine ⟨?_,fun hv => mem_image_of_mem _ hv⟩
  intro hv
  obtain ⟨u,hu,he⟩ := mem_image.mp hv
  cases hq : G.merge hm C v with
  | none =>
    exact (h u v ((G.merge_none hm C).mp (he.trans hq)) ((G.merge_none hm C).mp hq)).mp hu
  | some w =>
    have huv := ((G.merge_some hm C).mp (he.trans hq)).trans ((G.merge_some hm C).mp hq).symm
    exact huv ▸ hu

variable [Fintype E] [DecidableEq E] {P : Finset E}
    {Q' : Finset (Live G.paid (G.merge hm C))}

theorem merge_lift_feasible (hp : G.GoodOn hm C P ∅)
    (hq : (G.contract (G.merge hm C)).Feasible Q') :
    G.Feasible (P ∪ Q'.map (original G.paid (G.merge hm C))) := by
  intro T ht
  by_cases hh : 2 ≤ (edgeCut G.free T).card + (edgeCut G.paid T ∩ P).card
  · exact hh.trans (Nat.add_le_add_left (card_le_card (inter_subset_inter_left
      (subset_union_left (s₁ := P)))) _)
  let q := G.merge hm C
  have he : lift q (T.image q) = T :=
    G.lift_merge_image hm C (hp T (lt_of_not_ge hh) (by simp))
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
  exact hq'.trans (Nat.add_le_add_left (card_le_card (inter_subset_inter_left subset_union_right)) _)

/-- Returning to the original labels costs at most the sum of the two purchases. -/
theorem merge_lift (hp : G.GoodOn hm C P ∅)
    (hq : (G.contract (G.merge hm C)).Feasible Q') :
    ∃ Q : Finset E, G.Feasible Q ∧ Q.card ≤ P.card + Q'.card := by
  refine ⟨_,G.merge_lift_feasible hm C hp hq,?_⟩
  exact (card_union_le _ _).trans (by rw [card_map])

end MAP.Network
