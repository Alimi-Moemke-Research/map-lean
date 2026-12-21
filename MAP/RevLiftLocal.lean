/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.RevExchangeAllowed
public import MAP.Recursion

/-!
# One local copy from the assignment exchange

One copy of any separator vertex b suffices. For a deleted separator
vertex, leave out its row and the component of b. For a deleted component
vertex, leave out b and the affected component. In either case one edge
at the copy finishes the matching.
-/

@[expose] public section
namespace MAP.RevLift

open Finset MAP.Matching MAP.Twins MAP.RevExchange
open Cslib.Combinatorics.HamiltonianAndGallai

variable {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {F X : Finset V} {H : Finset (Finset V)} {b : V}

/-- One new vertex is enough if the original set has a perfect
matching and every deletion can be paired with a neighbor of b or b
itself to leave a matchable set. -/
theorem one_copy_of_matching
    (hfull : Matchable G X)
    (hmiss : ∀ x ∈ X, ∃ y ∈ X, y ≠ x ∧ (b = y ∨ G.Adj b y) ∧ Matchable G (X \ {x,y})) :
    IsFactorCritical ((graph G b 1).induce (↑(expanded X 1) : Set (V ⊕ Fin 1))) := by
  let z : V ⊕ Fin 1 := .inr 0
  have fresh (S : Finset V) : z ∉ S.map (orig 1) := by
    intro hz
    obtain ⟨_,_,he⟩ := mem_map.mp hz
    exact Sum.inl_ne_inr he
  have heq : expanded X 1 = insert z (X.map (orig 1)) := by
    ext v
    cases v with
    | inl v =>
      change orig 1 v ∈ expanded X 1 ↔ orig 1 v ∈ _
      rw [orig_mem_expanded,mem_insert,mem_map']
      exact (or_iff_right Sum.inl_ne_inr).symm
    | inr i =>
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      exact iff_of_true (inr_mem_disjSum.mpr (mem_univ _)) (mem_insert_self _ _)
  have lift (S : Finset V) : Matchable G S → Matchable (graph G b 1) (S.map (orig 1)) :=
    (exists_matching_map_iff (orig 1) (orig_adj G b 1) S).mp
  rw [heq]
  refine (factorCritical_induce_iff _ _).mpr ⟨⟨z,mem_insert_self _ _⟩,?_⟩
  intro t ht
  rcases mem_insert.mp ht with rfl | ht
  · rw [erase_insert (fresh X)]
    exact lift X hfull
  obtain ⟨x,hx,rfl⟩ := mem_map.mp ht
  obtain ⟨y,hy,hyx,hby,hm⟩ := hmiss x hx
  have adj : (graph G b 1).Adj z (orig 1 y) := ⟨Sum.inr_ne_inl,hby⟩
  have dis : Disjoint ({z,orig 1 y} : Finset (V ⊕ Fin 1)) ((X \ {x,y}).map (orig 1)) :=
    disjoint_insert_left.mpr ⟨fresh _,disjoint_singleton_left.mpr
      (fun h => (mem_sdiff.mp ((mem_map' _).mp h)).2 (by simp))⟩
  have h := (matchable_pair adj).union (lift _ hm) dis
  have rel : insert y (X \ {x,y}) = X.erase x := by
    ext w
    by_cases hw : w = y
    · subst w
      simp [hy,hyx]
    · simp [hw,and_comm]
  rw [insert_union,singleton_union,← map_insert,rel,map_erase] at h
  rw [erase_insert_of_ne (show z ≠ orig 1 x from Sum.inr_ne_inl)]
  exact h

/-- The bijection gives a contact of b in its assigned component.
The two prescribed holes supplied by the exchange are completed by
the actual edge or its copy, depending on the deletion. -/
theorem one_copy
    (hp : (H : Set (Finset V)).PairwiseDisjoint id)
    (hd : Disjoint F (H.biUnion id))
    (hfc : ∀ L ∈ H, IsFactorCritical (G.induce (L : Set V)))
    (g : ↥F ≃ ↥H) (hg : ∀ a, a.val ∈ neighborhood G (g a).val)
    (hex : Exchanges (neighborhood G) F H) (hb : b ∈ F) :
    IsFactorCritical ((graph G b 1).induce
      (↑(expanded (F ∪ H.biUnion id) 1) : Set (V ⊕ Fin 1))) := by
  let X := F ∪ H.biUnion id
  let C := g ⟨b,hb⟩
  obtain ⟨y,hy,hby⟩ := (mem_neighborhood.mp (hg ⟨b,hb⟩)).2
  have hbX : b ∈ X := mem_union_left _ hb
  have hyH : y ∈ H.biUnion id := mem_biUnion.mpr ⟨_,C.property,hy⟩
  have hyX : y ∈ X := mem_union_right _ hyH
  have hfull : Matchable G X := by
    have hm : Matchable G (X \ {b,y}) := inside hp hd hfc hex hb C.property hy
    have h := (matchable_pair (show G.Adj b y from hby)).union hm
      (disjoint_left.mpr fun _ hv hv' => (mem_sdiff.mp hv').2 hv)
    rw [union_sdiff_of_subset (insert_subset hbX (singleton_subset_iff.mpr hyX))] at h
    exact h
  refine one_copy_of_matching hfull ?_
  intro x hx
  rcases mem_union.mp hx with hx | hx
  · exact ⟨y,hyX,fun h => disjoint_right.mp hd hyH (h.symm ▸ hx),
      .inr hby,inside hp hd hfc hex hx C.property hy⟩
  · obtain ⟨K,hK,hxK⟩ := mem_biUnion.mp hx
    refine ⟨b,hbX,fun h => disjoint_left.mp hd hb (h.symm ▸ hx),.inl rfl,?_⟩
    rw [pair_comm]
    exact inside hp hd hfc hex hb hK hxK

omit [Fintype V] in
/-- The projection of the induced graph supplies a witness with
exactly one new vertex in its domain. -/
theorem expandable_one (hb : b ∈ X)
    (hc : IsFactorCritical ((graph G b 1).induce (↑(expanded X 1) : Set (V ⊕ Fin 1)))) :
    Expandable G X 1 := by
  let S := expanded X 1
  let K := (graph G b 1).induce (S : Set (V ⊕ Fin 1))
  let π : ↥S → V := fun a => project b 1 a.val
  refine ⟨↥S, inferInstance, inferInstance, K, inferInstance, π, hc, ?_, ?_, ?_⟩
  · have him : univ.image π = S.image (project b 1) := by
      ext v
      constructor
      · intro hv
        obtain ⟨u,_,rfl⟩ := mem_image.mp hv
        exact mem_image.mpr ⟨u.val,u.property,rfl⟩
      · intro hv
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
        exact mem_image.mpr ⟨⟨u,hu⟩,mem_univ _,rfl⟩
    exact him.trans (expanded_image hb)
  · intro a b
    exact and_congr_left' (not_congr Subtype.val_inj)
  · rw [Fintype.card_coe, show S = expanded X 1 from rfl, expanded_card]

end MAP.RevLift
