/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ExpansionBackend

/-!
# The local expansion on numbered positions

The first positions name the distinct vertices of the chosen region.
The remaining positions name copies of the chosen separator vertex.
Mapping each position to the corresponding summand in the local
expansion transports all the deletion matchings to the encoded graph.
-/

@[expose] public section
namespace MAP.Backend

open Finset MAP.Matching MAP.Twins MAP.Backend.Separator
open Cslib.Combinatorics.HamiltonianAndGallai
open Cslib.Complexity Turing.MultiTapeTM

variable (G : Cslib.Complexity.Graph)

def localNames : List ℕ := (localPlan G).1 ++ (localPlan G).2

@[fun_prop] theorem localNames_polytime :
    ComputableInPolyTime localNames encGraph encNames := by
  unfold localNames
  fun_prop

theorem localPlan_first : (localPlan G).1.Nodup ∧ (localPlan G).1 ⊆ G.vertices := by
  unfold localPlan
  split
  · exact ⟨G.nodup_distinctVertices,fun _ h => Cslib.Complexity.Graph.mem_distinctVertices.mp h⟩
  · exact ⟨scopeNames_nodup _ _,fun _ h => ((mem_scopeNames _ _).mp h).1⟩

theorem localPlan_second_subset (conn : G.induced.Connected) :
    (localPlan G).2 ⊆ (localPlan G).1 := by
  by_cases hc : IsFactorCritical G.induced
  · rw [localPlan,ite_eq_left ((criticalTest_spec G conn).mpr hc)]
    exact List.nil_subset _
  obtain ⟨b,t,hb,hr,_⟩ := localPlan_critical G conn hc
  rw [hr]
  intro a ha
  rw [(List.mem_replicate.mp ha).2]
  exact (mem_decodeNames G _).mp hb

theorem localNames_subset (conn : G.induced.Connected) : localNames G ⊆ G.vertices :=
  List.append_subset.mpr ⟨(localPlan_first G).2,
    (localPlan_second_subset G conn).trans (localPlan_first G).2⟩

theorem decode_localNames (conn : G.induced.Connected) :
    decodeNames G (localNames G) = decodeNames G (localPlan G).1 := by
  ext v
  rw [mem_decodeNames,mem_decodeNames,localNames,List.mem_append]
  exact or_iff_left_of_imp (fun h => localPlan_second_subset G conn h)

theorem localNames_ne_nil (conn : G.induced.Connected) : localNames G ≠ [] := by
  obtain ⟨v,hv⟩ := (localPlan_spec G conn).1
  rw [← decode_localNames G conn,mem_decodeNames] at hv
  exact List.ne_nil_of_mem hv

theorem decodeNames_card {xs : List ℕ} (hn : xs.Nodup) (hs : xs ⊆ G.vertices) :
    (decodeNames G xs).card = xs.length := by
  have he : (decodeNames G xs).image Subtype.val = xs.toFinset := by
    ext x
    rw [mem_image,List.mem_toFinset]
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact (mem_decodeNames _ _).mp hu
    exact fun hx => ⟨⟨x,hs hx⟩,(mem_decodeNames _ _).mpr hx,rfl⟩
  rw [← card_image_of_injective _ Subtype.val_injective,he,List.toFinset_card_of_nodup hn]

theorem localNames_length :
    (localNames G).length = (decodeNames G (localPlan G).1).card + (localPlan G).2.length := by
  rw [localNames,List.length_append,decodeNames_card G (localPlan_first G).1 (localPlan_first G).2]

theorem twinGraph_card (xs : List ℕ) :
    Fintype.card {k // k ∈ (twinGraph G xs).vertices} = xs.length := by
  rw [Cslib.Complexity.Graph.card_vertexSubtype]
  change (List.range xs.length).toFinset.card = xs.length
  rw [List.toFinset_card_of_nodup List.nodup_range,List.length_range]

private theorem critical_of_embedding {U W : Type} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {H : SimpleGraph U} {J : SimpleGraph W}
    [DecidableRel H.Adj] [DecidableRel J.Adj] {X : Finset W} (f : U ↪ W)
    (adj : ∀ i j, H.Adj i j ↔ J.Adj (f i) (f j)) (he : univ.map f = X)
    (hc : IsFactorCritical (J.induce (X : Set W))) : IsFactorCritical H := by
  obtain ⟨hne,hm⟩ := (factorCritical_induce_iff J X).mp hc
  rw [← he,map_nonempty] at hne
  refine (factorCritical_iff H).mpr ⟨hne.to_type,?_⟩
  intro i
  apply (exists_matching_map_iff f adj _).mpr
  rw [map_erase,he]
  exact hm _ (he ▸ mem_map.mpr ⟨i,mem_univ _,rfl⟩)


/-- The suffix positions give distinct new representatives, even though
all of them have the same projection. -/
theorem twinGraph_positions (xs : List ℕ) (hn : xs.Nodup) (hs : xs ⊆ G.vertices)
    (b : {j // j ∈ G.vertices}) (t : ℕ) :
    let names := xs ++ List.replicate t b.val
    ∃ f : {k // k ∈ (twinGraph G names).vertices} ↪ ({j // j ∈ G.vertices} ⊕ Fin t),
      univ.map f = expanded (decodeNames G xs) t ∧
      ∀ i, (project b t (f i)).val = nameAt names i.val := by
  let names := xs ++ List.replicate t b.val
  let U := {k // k ∈ (twinGraph G names).vertices}
  have bound (i : U) : i.val < xs.length + t := by
    simpa only [names,List.length_append,List.length_replicate] using
      (twinGraph_vertex G names).mp i.property
  let pos : U → ({j // j ∈ G.vertices} ⊕ Fin t) := fun i =>
    if h : i.val < xs.length then .inl ⟨xs[i.val],hs (List.getElem_mem h)⟩
    else .inr ⟨i.val - xs.length, by have := bound i; omega⟩
  have inj : Function.Injective pos := by
    intro i j he
    apply Subtype.ext
    unfold pos at he
    split at he <;> split at he
    · exact hn.getElem_inj_iff.mp (congrArg Subtype.val (Sum.inl.inj he))
    · contradiction
    · contradiction
    · have h := congrArg Fin.val (Sum.inr.inj he)
      dsimp only at h
      omega
  let f : U ↪ ({j // j ∈ G.vertices} ⊕ Fin t) := ⟨pos,inj⟩
  refine ⟨f,eq_of_subset_of_card_le ?_ ?_,?_⟩
  · intro z hz
    obtain ⟨i,_,rfl⟩ := mem_map.mp hz
    change pos i ∈ expanded (decodeNames G xs) t
    unfold pos
    split
    next hi => exact inl_mem_disjSum.mpr ((mem_decodeNames G xs).mpr (List.getElem_mem hi))
    next => exact inr_mem_disjSum.mpr (mem_univ _)
  · rw [card_map,card_univ,twinGraph_card,expanded_card,decodeNames_card G hn hs]
    simp only [List.length_append,List.length_replicate,le_refl]
  · intro i
    change (project b t (pos i)).val = nameAt names i.val
    unfold pos
    rw [nameAt,List.getElem?_eq_getElem ((twinGraph_vertex G names).mp i.property)]
    split
    next hi =>
      change xs[i.val] = (xs ++ List.replicate t b.val)[i.val]'(by
        rw [List.length_append]; omega)
      exact (List.getElem_append_left hi).symm
    next hi =>
      change b.val = (xs ++ List.replicate t b.val)[i.val]'((twinGraph_vertex G names).mp i.property)
      rw [List.getElem_append_right (Nat.le_of_not_gt hi),List.getElem_replicate]

/-- Factor-criticality on a local expansion gives factor-criticality
on its encoded positions. -/
theorem twinGraph_critical (xs : List ℕ) (hn : xs.Nodup) (hs : xs ⊆ G.vertices)
    (b : {j // j ∈ G.vertices}) (t : ℕ)
    (hc : IsFactorCritical ((Twins.graph G.induced b t).induce
      (↑(expanded (decodeNames G xs) t) : Set ({j // j ∈ G.vertices} ⊕ Fin t)))) :
    IsFactorCritical (twinGraph G (xs ++ List.replicate t b.val)).induced := by
  obtain ⟨f,he,hp⟩ := twinGraph_positions G xs hn hs b t
  refine critical_of_embedding f ?_ he hc
  intro i j
  rw [twinGraph_adj,← hp i,← hp j,Subtype.val_inj]
  change _ ↔ f i ≠ f j ∧ _
  rw [f.injective.ne_iff]
  rfl


/-- The factor-critical stopping case uses just the original vertices.
Otherwise the encoded list realizes the prescribed local expansion. -/
theorem localNames_critical (conn : G.induced.Connected) :
    IsFactorCritical (twinGraph G (localNames G)).induced := by
  obtain ⟨hn,hs⟩ := localPlan_first G
  unfold localNames
  by_cases hc : IsFactorCritical G.induced
  · obtain ⟨b⟩ := conn.nonempty
    have hplan : localPlan G = (G.distinctVertices,[]) := by
      rw [localPlan,ite_eq_left ((criticalTest_spec G conn).mpr hc)]
    have he : expanded (decodeNames G (localPlan G).1) 0 =
        (univ : Finset {j // j ∈ G.vertices}).map (orig 0) := by
      ext z
      cases z with
      | inl v =>
        change orig 0 v ∈ expanded _ 0 ↔ orig 0 v ∈ _
        rw [orig_mem_expanded,mem_map',mem_decodeNames,hplan]
        exact iff_of_true (Cslib.Complexity.Graph.mem_distinctVertices.mpr v.property)
          (mem_univ _)
      | inr i => exact Fin.elim0 i
    have hf : IsFactorCritical (G.induced.induce
        (↑(univ : Finset {j // j ∈ G.vertices}) : Set {j // j ∈ G.vertices})) := by
      obtain ⟨_,hdel⟩ := (factorCritical_iff _).mp hc
      exact (factorCritical_induce_iff _ _).mpr ⟨⟨b,mem_univ _⟩,fun v _ => hdel v⟩
    rw [show (localPlan G).2 = List.replicate 0 b.val from congrArg Prod.snd hplan]
    apply twinGraph_critical G _ hn hs b 0
    rw [he]
    exact critical_map hf
  obtain ⟨b,t,_,ht,hfc⟩ := localPlan_critical G conn hc
  rw [ht]
  exact twinGraph_critical G _ hn hs b t hfc

end MAP.Backend
