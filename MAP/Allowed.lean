/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Deletion
public import MAP.GallaiConnected
public import MAP.Prescribe
public import MAP.Saturation

/-!
# Allowed edges across component cuts (Lemma 3.1)

The graph keeps its original vertex type. Isolating i contributes a
singleton component to the Gallai–Edmonds decomposition. Delete that
component from the family and put i in the separator.
-/

@[expose] public section
namespace MAP.Matching

open Finset SimpleGraph MAP.Separator MAP.Gallai
open Cslib.Combinatorics.HamiltonianAndGallai

variable {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {i : V} {A C F K : Finset V} {D : Finset (Finset V)}

/-- The decomposition of the graph obtained by isolating i, with
the singleton removed and all matching witnesses lifted back to G. -/
structure Barrier (G : SimpleGraph V) [DecidableRel G.Adj] (i : V)
    (A C : Finset V) (D : Finset (Finset V)) : Prop where
  mem : i ∈ A
  pairwise : (D : Set (Finset V)).PairwiseDisjoint id
  ac : Disjoint A C
  ad : Disjoint A (D.biUnion id)
  cd : Disjoint C (D.biUnion id)
  cover : A ∪ C ∪ D.biUnion id = univ
  count : 2 * maxMatchingSize G + D.card = Fintype.card V + A.card
  odd : ∀ L ∈ D, Odd L.card
  connected : ∀ L ∈ D, (G.induce (L : Set V)).Connected
  exits : ∀ L ∈ D, ∀ w ∈ L, ∀ a, G.Adj w a → a ∉ L → a ∈ A
  critical : ∀ L ∈ D, ∀ w ∈ L, ∃ M, IsEdgeMatching G M ∧ matchedFinset M = L.erase w
  perfect : ∃ M, IsEdgeMatching G M ∧ matchedFinset M = C

theorem barrier_of_nonexposable (hi : i ∉ gallaiD G) :
    let H := keep G (univ.erase i)
    Barrier G i (insert i (gallaiA H)) (gallaiC H)
      ((inducedCompFinsets H (gallaiD H)).erase {i}) := by
  let H := keep G (univ.erase i)
  let T := inducedCompFinsets H (gallaiD H)
  let R := T.erase {i}
  have his : ∀ w, ¬ H.Adj i w := fun _ h => (mem_erase.mp h.2.1).1 rfl
  have hd := isolated_in_D H his
  have hsing : {i} ∈ T := component_of_isolated H his
  have hp := gallai_partition_props H
  have hia := disjoint_left.mp hp.disjoint_DA hd
  have hic := disjoint_left.mp hp.disjoint_DC hd
  have hsub : R ⊆ T := erase_subset _ _
  have hnot (L) (hL : L ∈ R) : i ∉ L := by
    have d := pairwise_components H (gallaiD H) (hsub hL) hsing (mem_erase.mp hL).1
    exact disjoint_right.mp d (mem_singleton_self _)
  have heq : R.biUnion id = (gallaiD H).erase i := by
    ext x
    rw [mem_erase, ← biUnion_components H (gallaiD H)]
    constructor
    · intro hx
      obtain ⟨L,hL,hxL⟩ := mem_biUnion.mp hx
      exact ⟨fun h => hnot L hL (h ▸ hxL),mem_biUnion.mpr ⟨L,hsub hL,hxL⟩⟩
    · rintro ⟨hne,hx⟩
      obtain ⟨L,hL,hxL⟩ := mem_biUnion.mp hx
      refine mem_biUnion.mpr ⟨L,mem_erase.mpr ⟨?_,hL⟩,hxL⟩
      rintro rfl
      exact hne (mem_singleton.mp hxL)
  change Barrier G i (insert i (gallaiA H)) (gallaiC H) R
  refine ⟨mem_insert_self .., fun _ h _ h' hne =>
      pairwise_components H _ (hsub h) (hsub h') hne, ?_, ?_, ?_, ?_, ?_,
      fun _ h => odd_component H (hsub h), ?_, ?_, ?_, ?_⟩
  · exact disjoint_insert_left.mpr ⟨hic,hp.disjoint_AC⟩
  · rw [heq]
    exact disjoint_insert_left.mpr ⟨notMem_erase _ _,hp.disjoint_DA.symm.mono_right (erase_subset _ _)⟩
  · rw [heq]
    exact hp.disjoint_DC.symm.mono_right (erase_subset _ _)
  · rw [heq]
    ext x
    have hu := hp.union_eq_univ
    have h : x ∈ gallaiD H ∪ gallaiA H ∪ gallaiC H := by rw [hu]; exact mem_univ _
    simp only [mem_union,mem_insert,mem_erase,mem_univ,iff_true] at h ⊢
    by_cases hxi : x = i
    · exact .inl (.inl (.inl hxi))
    rcases h with (h|h)|h
    · exact .inr ⟨hxi,h⟩
    · exact .inl (.inl (.inr h))
    · exact .inl (.inr h)
  · rw [card_insert_of_notMem hia]
    have hdel : maxMatchingSize H + 1 = maxMatchingSize G := nonexposable_count hi
    have hcount : 2 * maxMatchingSize H + T.card = Fintype.card V + (gallaiA H).card :=
      (edmonds_gallai_decomposition H).2.2.2
    have he : R.card + 1 = T.card := card_erase_add_one hsing
    clear * - hdel hcount he
    omega
  · intro L hL
    exact SimpleGraph.Connected.mono (G := H.induce (L : Set V)) (fun _ _ h => h.1)
      (mem_inducedCompFinsets_props H _ (hsub hL)).connected
  · intro L hL w hw a ha hn
    by_cases hai : a = i
    · exact mem_insert.mpr (.inl hai)
    have hwi : w ≠ i := fun e => hnot L hL (e ▸ hw)
    exact mem_insert.mpr (.inr (Gallai.exits H (hsub hL) hw hn
      ⟨ha,mem_erase.mpr ⟨hwi,mem_univ _⟩,mem_erase.mpr ⟨hai,mem_univ _⟩⟩))
  · intro L hL w hw
    obtain ⟨M,hm,hc⟩ := delete_in_component H (hsub hL) hw
    exact ⟨M,(matching_keep_iff.mp hm).1,hc⟩
  · obtain ⟨M,hm,hc⟩ := perfect_C H
    exact ⟨M,(matching_keep_iff.mp hm).1,hc⟩

namespace Barrier
variable (h : Barrier G i A C D)
include h

theorem avoids (hK : K ∈ D) : i ∉ K := fun hi =>
  disjoint_left.mp h.ad h.mem (mem_biUnion.mpr ⟨K,hK,hi⟩)

theorem neighbors_subset (hK : K ∈ D) : neighborhood G K ⊆ A := by
  intro u hu
  obtain ⟨hn,v,hv,he⟩ := mem_neighborhood.mp hu
  exact h.exits K hK v hv u he.symm hn

theorem neighbors_nonempty (conn : G.Connected) (hK : K ∈ D) :
    (neighborhood G K).Nonempty := by
  by_contra ht
  have hn := h.avoids hK
  obtain ⟨m,hm⟩ := h.odd K hK
  have heq := eq_univ_of_closed G conn (K := K) (card_pos.mp (by omega)) (by
    intro x hx y hadj
    by_contra hy
    exact ht ⟨y,mem_neighborhood.mpr ⟨hy,x,hx,hadj.symm⟩⟩)
  exact hn (by rw [heq]; exact mem_univ _)

theorem card_le : A.card ≤ D.card := by
  obtain ⟨M,hm,hc⟩ := exists_isMaxEdgeMatching G
  have hl := card_le_univ (matchedFinset M)
  rw [matchedFinset_card_eq_two_mul hm, hc] at hl
  have := h.count
  omega

theorem allowed (hFA : F ⊆ A) (hmin : Minimal D (neighborhood G) F)
    (hK : K ∈ confined D (neighborhood G) F)
    {u v : V} (hv : v ∈ K) (hu : u ∉ K) (hadj : G.Adj u v) : Allowed G u v :=
  prescribe h.pairwise h.ac h.ad h.cd h.odd h.exits h.critical h.perfect
    h.cover h.count hFA hmin hK hv hu hadj

end Barrier

/-- Structural part of Lemma 3.1. All exits from all confined components
are allowed simultaneously as a property of the graph. The matching
witness may be different for different exits. -/
theorem allowed_edges (conn : G.Connected) (hi : i ∉ gallaiD G) :
    ∃ (A C : Finset V) (D : Finset (Finset V)) (F : Finset V),
      Barrier G i A C D ∧ (∀ L ∈ D, (neighborhood G L).Nonempty) ∧
      F ⊆ A ∧ Minimal D (neighborhood G) F ∧
      ∀ L ∈ confined D (neighborhood G) F, ∀ v ∈ L, ∀ u ∉ L, G.Adj u v → Allowed G u v := by
  have h := barrier_of_nonexposable hi
  obtain ⟨S,hS,hmin⟩ := exists_minimal ⟨i,h.mem⟩ h.card_le
    (N := neighborhood G) (fun _ hK => h.neighbors_subset hK)
  exact ⟨_,_,_,S,h,fun _ hK => h.neighbors_nonempty conn hK,hS,hmin,
    fun _ hK _ hv _ hu hadj => h.allowed hS hmin hK hv hu hadj⟩

end MAP.Matching
