/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Unused
public import MAP.Merge
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Unused flexibility charges after merging blocks

A contracted vertex has no incident free edge. Every eligible vertex
therefore has a singleton fibre under the contraction, and its singleton
cut has exactly the old excess. Preservation of exposure then bounds
both unused excess and the number of remaining positive candidate labels.
-/

@[expose] public section
noncomputable section
namespace MAP.Endpoint

open Finset
open Cslib.Combinatorics.HamiltonianAndGallai

set_option synthInstance.maxSize 512

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq F]
    (G : Network V F E) (hm : G.FreeMatching) (C : Finset G.Block)

omit [Fintype E] in
theorem merge_lift_singleton {v : V} (hv : G.blockOf hm v ∉ C) :
    Contraction.lift (G.merge hm C) {G.merge hm C v} = {v} := by
  have he : G.merge hm C v = some ⟨v,hv⟩ := (G.merge_some hm C).mpr rfl
  ext u
  rw [Contraction.mem_lift,mem_singleton,he,G.merge_some,mem_singleton]

/-- Surviving vertices keep the excess of their singleton cuts. -/
theorem merge_excess (x : E → ℝ) {v : V} (hv : G.blockOf hm v ∉ C) :
    (G.contract (G.merge hm C)).excess (fun e => x e.val) (G.merge hm C v) = G.excess x v := by
  simp only [Network.excess,Network.contract,Contraction.card_edgeCut,
    Contraction.sum_edgeCut,merge_lift_singleton G hm C hv]

variable (A : Finset G.Block) (o : Orientation G) (x : E → ℝ)
    (hm' : (G.contract (G.merge hm C)).FreeMatching)
    (A' : Finset (G.contract (G.merge hm C)).Block)
    (o' : Orientation (G.contract (G.merge hm C)))
    (S : Finset F) (S' : Finset (Contraction.Live G.free (G.merge hm C)))

theorem merge_root_ineligible : none ∉ eligible (G.contract (G.merge hm C)) A' hm' o' S' := by
  intro hn
  obtain ⟨f,hf⟩ := (mem_filter.mp hn).2.1
  exact G.merge_free_avoids hm C f hf

variable (hpres : ∀ v, G.blockOf hm v ∉ C →
    project G A hm o v ∈ gallaiD (graph G A hm o S) →
    project (G.contract (G.merge hm C)) A' hm' o' (G.merge hm C v) ∈
        gallaiD (graph (G.contract (G.merge hm C)) A' hm' o' S'))

include hpres in
/-- Every surviving eligible vertex was eligible before contraction. -/
theorem merge_eligible :
    Contraction.lift (G.merge hm C) (eligible (G.contract (G.merge hm C)) A' hm' o' S') ⊆
      eligible G A hm o S := by
  intro v hv
  have hv' := (Contraction.mem_lift (G.merge hm C)).mp hv
  have hout : G.blockOf hm v ∉ C := fun h =>
    merge_root_ineligible G hm C hm' A' o' S' ((G.merge_none hm C).mpr h ▸ hv')
  obtain ⟨⟨f,hf⟩,hne⟩ := (mem_filter.mp hv').2
  have he : G.merge hm C v = some ⟨v,hout⟩ := (G.merge_some hm C).mpr rfl
  rw [he] at hf
  exact mem_filter.mpr ⟨mem_univ _,⟨f.val,(G.merge_free_some hm C f _).mp hf⟩,
    fun h => hne (hpres v hout h)⟩

/-- The remaining excess after contraction equals the original excess
summed over the lift of the surviving eligible vertices. -/
theorem merge_remaining_eq :
    remaining (G.contract (G.merge hm C)) A' hm' o' (fun e => x e.val) S' =
      ∑ v ∈ Contraction.lift (G.merge hm C) (eligible (G.contract (G.merge hm C)) A' hm' o' S'),
        G.excess x v := by
  let B := eligible (G.contract (G.merge hm C)) A' hm' o' S'
  have hn : none ∉ B := merge_root_ineligible G hm C hm' A' o' S'
  have hout {v : V} (hv : v ∈ Contraction.lift (G.merge hm C) B) : G.blockOf hm v ∉ C :=
    fun h => hn ((G.merge_none hm C).mpr h ▸ (Contraction.mem_lift (G.merge hm C)).mp hv)
  symm
  refine sum_bij (fun v _ => G.merge hm C v)
    (fun _ hv => (Contraction.mem_lift (G.merge hm C)).mp hv) ?_ ?_ ?_
  · intro u hu v _ huv
    have he : G.merge hm C u = some ⟨u,hout hu⟩ := (G.merge_some hm C).mpr rfl
    exact ((G.merge_some hm C).mp (huv.symm.trans he)).symm
  · rintro (_|u) hu
    · exact (hn hu).elim
    have he : G.merge hm C u.val = some u := (G.merge_some hm C).mpr rfl
    exact ⟨u.val,(Contraction.mem_lift (G.merge hm C)).mpr (he.symm ▸ hu),he⟩
  · intro v hv
    exact (merge_excess G hm C x (hout hv)).symm

include hpres in
/-- Each remaining candidate in the quotient has the same positive
value and an eligible endpoint in the original network. -/
theorem merge_candidates :
    (candidates (G.contract (G.merge hm C)) A' hm' o' (fun e => x e.val) S').map
      (Contraction.original G.paid (G.merge hm C)) ⊆
      candidates G A hm o x S := by
  intro i hi
  obtain ⟨e,he,rfl⟩ := mem_map.mp hi
  obtain ⟨hpos,p,hp,hpe⟩ := (mem_filter.mp he).2
  obtain ⟨v,hv,rfl⟩ := Sym2.mem_map.mp hpe
  have he' := merge_eligible G hm C A o hm' A' o' S S' hpres
    ((Contraction.mem_lift (G.merge hm C)).mpr hp)
  exact mem_filter.mpr ⟨mem_univ _,hpos,v,he',hv⟩

/-- Preserving exposure away from the contracted blocks cannot increase
the available excess or the number of candidate labels. -/
theorem merge_unused (hV : 2 ≤ Fintype.card V) (hx : G.CutBounds x)
    (hp : ∀ v, G.blockOf hm v ∉ C →
      project G A hm o v ∈ gallaiD (graph G A hm o S) →
      project (G.contract (G.merge hm C)) A' hm' o' (G.merge hm C v) ∈
        gallaiD (graph (G.contract (G.merge hm C)) A' hm' o' S')) :
    remaining (G.contract (G.merge hm C)) A' hm' o' (fun e => x e.val) S' ≤
      remaining G A hm o x S ∧
    (candidates (G.contract (G.merge hm C)) A' hm' o' (fun e => x e.val) S').card ≤
      (candidates G A hm o x S).card := by
  constructor
  · rw [merge_remaining_eq]
    exact sum_le_sum_of_subset_of_nonneg (merge_eligible G hm C A o hm' A' o' S S' hp)
      (fun v _ _ => G.excess_nonneg hV hx v)
  · simpa only [card_map] using
      card_le_card (merge_candidates G hm C A o x hm' A' o' S S' hp)

end MAP.Endpoint
