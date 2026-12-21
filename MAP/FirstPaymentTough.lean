/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.FirstPayment
public import MAP.ElementaryBarrier
public import MAP.BlockComponent

/-!
# Toughness after copying the root

Project the surviving representatives to their original vertices.
Each surviving component contains all surviving representatives
of a component of the original induced graph. A missing original
vertex requires the deletion of all its representatives.
-/

@[expose] public section
namespace MAP.Twins

open Finset MAP.Matching Cslib.Combinatorics.HamiltonianAndGallai

variable {V U : Type} [Fintype V] [Fintype U] [DecidableEq V] [DecidableEq U]
    {J : SimpleGraph V} [DecidableRel J.Adj] {K : SimpleGraph U} [DecidableRel K.Adj]
    {π : U → V}

omit [Fintype V] in
private theorem component_in_closed {X S : Finset V} {v : V} (hv : v ∈ X)
    (hclosed : ∀ a ∈ X, ∀ b ∈ S, J.Adj a b → b ∈ X) :
    iterInducedNbh J S S.card {v} ⊆ X := by
  suffices h : ∀ n : ℕ, ∀ A ⊆ X, iterInducedNbh J S n A ⊆ X from
    h _ _ (singleton_subset_iff.mpr hv)
  intro n
  induction n with
  | zero => exact fun _ ha => ha
  | succ n ih =>
    intro A ha
    rw [iterInducedNbh]
    refine ih _ (union_subset ha ?_)
    intro b hb
    obtain ⟨a,ha',hb⟩ := mem_biUnion.mp hb
    exact hclosed a (ha ha') b (mem_filter.mp hb).1 (mem_filter.mp hb).2

omit [Fintype U] [Fintype V] in
/-- Two distinct surviving components cannot contain representatives
of the same component of the projected induced graph. -/
theorem component_count_pullback (S : Finset U)
    (hadj : ∀ x y, K.Adj x y ↔ x ≠ y ∧ (π x = π y ∨ J.Adj (π x) (π y))) :
    (inducedCompFinsets K S).card ≤ (inducedCompFinsets J (S.image π)).card := by
  let L := inducedCompFinsets K S
  let T := S.image π
  have hex (C : ↥L) : C.val.Nonempty := (mem_inducedCompFinsets_props K S C.property).nonempty
  choose v hv using hex
  have hvs (C : ↥L) := (mem_inducedCompFinsets_props K S C.property).subset (hv C)
  let f : ↥L → ↥(inducedCompFinsets J T) := fun C =>
    ⟨iterInducedNbh J T T.card {π (v C)},
     mem_image.mpr ⟨_,mem_image_of_mem π (hvs C),rfl⟩⟩
  have hsub (C : ↥L) : (f C).val ⊆ C.val.image π := by
    refine component_in_closed (mem_image_of_mem π (hv C)) ?_
    intro a ha b hb hab
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    have hxy := (hadj x y).mpr ⟨fun h => hab.ne (congrArg π h),.inr hab⟩
    exact mem_image_of_mem π
      ((mem_inducedCompFinsets_props K S C.property).closed x hx y hy hxy)
  refine card_le_card_of_injective (f := f) ?_
  intro C D he
  have hvC : π (v C) ∈ (f C).val :=
    subset_iterInducedNbh J T T.card {π (v C)} (mem_singleton_self _)
  rw [he] at hvC
  obtain ⟨x,hx,hxv⟩ := mem_image.mp (hsub D hvC)
  have hvD : v C ∈ D.val := by
    by_cases h : x = v C
    · exact h ▸ hx
    exact (mem_inducedCompFinsets_props K S D.property).closed x hx _ (hvs C)
      ((hadj _ _).mpr ⟨h,.inl hxv⟩)
  apply Subtype.ext
  by_contra hn
  exact disjoint_left.mp (inducedCompFinsets_pairwiseDisjoint K S C.val C.property
    D.val D.property hn) (hv C) hvD

/-- Copying any collection of vertices as true twins preserves toughness
of a connected graph. -/
theorem tough_pullback (ht : Tough J) (hc : J.Connected) (hπ : Function.Surjective π)
    (hadj : ∀ x y, K.Adj x y ↔ x ≠ y ∧ (π x = π y ∨ J.Adj (π x) (π y))) :
    Tough K := by
  intro A ha
  apply (component_count_pullback (univ \ A) hadj).trans
  let T := (univ \ A).image π
  change (inducedCompFinsets J T).card ≤ A.card
  by_cases hn : (univ \ T).Nonempty
  · have hsub : univ \ T ⊆ A.image π := by
      intro v hv
      obtain ⟨x,rfl⟩ := hπ v
      by_cases hx : x ∈ A
      · exact mem_image_of_mem π hx
      exact ((mem_sdiff.mp hv).2 (mem_image_of_mem π
        (mem_sdiff.mpr ⟨mem_univ _,hx⟩))).elim
    have h := ht _ hn
    rw [show univ \ (univ \ T) = T by ext; simp] at h
    exact h.trans ((card_le_card hsub).trans card_image_le)
  have he : T = univ := eq_univ_of_forall fun x => by
    by_contra hx
    exact hn ⟨x,mem_sdiff.mpr ⟨mem_univ _,hx⟩⟩
  have hsub : inducedCompFinsets J T ⊆ {univ} := by
    intro C hC
    have hp := mem_inducedCompFinsets_props J T hC
    exact mem_singleton.mpr (Gallai.eq_univ_of_closed J hc hp.nonempty
      (fun x hx y => hp.closed x hx y (he.symm ▸ mem_univ _)))
  exact (card_le_card hsub).trans ((card_singleton _).le.trans (card_pos.mpr ha))

/-- The extra representative makes the order odd. Toughness then
provides a perfect matching after any one vertex is deleted. -/
theorem double_critical (ht : Tough J) (hc : J.Connected) (he : Even (Fintype.card V)) (r : V) :
    IsFactorCritical (graph J r 1) := by
  have hs : Function.Surjective (project r 1) := fun v => ⟨orig 1 v,rfl⟩
  have ha (x y) : (graph J r 1).Adj x y ↔ x ≠ y ∧
      (project r 1 x = project r 1 y ∨ J.Adj (project r 1 x) (project r 1 y)) := Iff.rfl
  apply (tough_pullback ht hc hs ha).factorCritical (connected_pullback hs ha hc)
  obtain ⟨m,hm⟩ := he
  refine ⟨m,?_⟩
  rw [Fintype.card_sum,Fintype.card_fin,hm,two_mul]

end MAP.Twins
