/- SPDX-License-Identifier: Apache-2.0 -/
module

public import EndpointBackend
public import ScaledWeight
public import FourCut
import MAP.Half
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import Mathlib.Tactic.Tauto

/-!
# Encoding doubled capacities for the four-cut test

Each free row and each paid row of value one contributes two occurrences
of its endpoints. Each half-link contributes one. Counts use the edge list
so that parallel labels retain their multiplicities.
-/

@[expose] public section
namespace MAP.Backend

open Finset MAP.EvenCuts Cslib.Multigraph Cslib.WeightedCut
open Cslib.Complexity Turing.MultiTapeTM

variable (I : Input) (O H : List ℕ)

/-- The edge list records units of capacity, including repeated endpoints. -/
def scaledGraph : Cslib.Complexity.Graph :=
  let free := I.2.1.map Prod.snd
  let full := (I.2.2.filter fun e => decide (e.1 ∈ O)).map Prod.snd
  let half := (I.2.2.filter fun e => decide (e.1 ∈ H)).map Prod.snd
  ⟨I.1, free ++ free ++ full ++ full ++ half⟩

@[fun_prop] theorem scaledGraph_polytime :
    ComputableInPolyTime (fun x : EndpointInput => scaledGraph x.1.1 x.1.2 x.2)
      encEndpointInput encGraph := by
  unfold scaledGraph
  dsimp only
  fun_prop

section Entries

variable {vs : List ℕ} {t : Table} (h : ValidTable vs t)
    (T : Finset {v // v ∈ vs})

private def crosses (e : ℕ × ℕ) : Bool :=
  decide (¬ (e.1 ∈ T.image Subtype.val ↔ e.2 ∈ T.image Subtype.val))

private theorem crosses_entry (e : Entry t) :
    crosses T e.val.2 = true ↔ e ∈ edgeCut (endpoints h) T := by
  let a : {v // v ∈ vs} := ⟨e.val.2.1,(h.2 _ e.property).1⟩
  let b : {v // v ∈ vs} := ⟨e.val.2.2,(h.2 _ e.property).2.1⟩
  have he : endpoints h e = s(a,b) := rfl
  have hm (v : {v // v ∈ vs}) : v.val ∈ T.image Subtype.val ↔ v ∈ T := by
    constructor
    · intro hv
      obtain ⟨u,hu,huv⟩ := mem_image.mp hv
      exact (Subtype.ext huv : u = v) ▸ hu
    exact fun hv => mem_image_of_mem _ hv
  rw [mem_cut_of_eq he,crosses,decide_eq_true_eq]
  change (¬ (a.val ∈ T.image Subtype.val ↔ b.val ∈ T.image Subtype.val)) ↔ _
  rw [hm,hm]
  tauto

/-- Count rows before projecting to endpoint pairs. Distinct keys ensure
that the selected rows themselves form a list without repetitions. -/
private theorem count_rows (q : Row → Bool) :
    ((t.filter q).map Prod.snd).countP (crosses T) =
      ((edgeCut (endpoints h) T).filter fun e => q e.val).card := by
  let rows := (t.filter q).filter (crosses T ∘ Prod.snd)
  have hn : rows.Nodup := ((h.1.of_map Prod.fst).filter _).filter _
  have he : rows.toFinset =
      ((edgeCut (endpoints h) T).filter fun e => q e.val).image Subtype.val := by
    ext r
    simp only [rows,List.mem_toFinset,List.mem_filter,Function.comp_apply,mem_image,mem_filter]
    constructor
    · rintro ⟨⟨hr,hq⟩,hc⟩
      exact ⟨⟨r,hr⟩,⟨(crosses_entry h T ⟨r,hr⟩).mp hc,hq⟩,rfl⟩
    · rintro ⟨e,⟨hc,hq⟩,rfl⟩
      exact ⟨⟨e.property,hq⟩,(crosses_entry h T e).mpr hc⟩
  rw [List.countP_map,List.countP_eq_length_filter,← List.toFinset_card_of_nodup hn,he,
    card_image_of_injective _ Subtype.val_injective]

private theorem count_all :
    (t.map Prod.snd).countP (crosses T) = (edgeCut (endpoints h) T).card := by
  simpa using count_rows h T (fun _ => true)

private theorem count_selected (xs : List ℕ) :
    ((t.filter fun e => decide (e.1 ∈ xs)).map Prod.snd).countP (crosses T) =
      (edgeCut (endpoints h) T ∩ selection t xs).card := by
  rw [count_rows h T]
  congr 1
  ext e
  simp

end Entries

variable (h : Valid I) (hd : Disjoint (selection I.2.2 O) (selection I.2.2 H))

include h in
theorem scaledGraph_valid :
    ∀ a ∈ (scaledGraph I O H).edges, a.1 ∈ I.1 ∧ a.2 ∈ I.1 := by
  intro a ha
  have good {t : Table} (ht : ValidTable I.1 t) (ha : a ∈ t.map Prod.snd) :
      a.1 ∈ I.1 ∧ a.2 ∈ I.1 := by
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
    exact ⟨(ht.2 _ hr).1,(ht.2 _ hr).2.1⟩
  have paid {q : Row → Bool} (ha : a ∈ (I.2.2.filter q).map Prod.snd) :
      a.1 ∈ I.1 ∧ a.2 ∈ I.1 := by
    apply good h.2
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
    exact List.mem_map.mpr ⟨r,(List.mem_filter.mp hr).1,rfl⟩
  simp only [scaledGraph,List.mem_append] at ha
  rcases ha with (((ha | ha) | ha) | ha) | ha
  · exact good h.1 ha
  · exact good h.1 ha
  · exact paid ha
  · exact paid ha
  · exact paid ha

include hd in
private theorem paid_units (e : Entry I.2.2) :
    scaledWeight I O H (.inr e) =
      (if e ∈ selection I.2.2 O then 2 else 0) +
      (if e ∈ selection I.2.2 H then 1 else 0) := by
  by_cases ho : e.val.1 ∈ O
  · have hh : e.val.1 ∉ H := fun hh =>
      disjoint_left.mp hd ((mem_selection _ _).mpr ho) ((mem_selection _ _).mpr hh)
    simp [ho,hh]
  · simp [ho]

include hd in
/-- The doubled capacity is the number of crossing units in the encoded list. -/
theorem rawCap_scaledGraph (T : Finset (Vtx I)) :
    rawCap I.1 (scaledGraph I O H).edges T =
      cap (Sum.elim (network I h).free (network I h).paid) (scaledWeight I O H) T := by
  change (scaledGraph I O H).edges.countP (crosses T) = cap (Half.ends (network I h)) _ _
  rw [Half.cap_ends]
  simp only [scaledGraph,List.countP_append,count_all h.1 T,count_selected h.2 T,
    scaledWeight_free,paid_units I O H hd,sum_add_distrib,← sum_filter,
    filter_mem_eq_inter,sum_const,smul_eq_mul,network]
  omega

/-- Test the doubled capacities without using a matching or cut oracle. -/
def scaledTest : Bool := fourCut (scaledGraph I O H)

@[fun_prop] theorem scaledTest_polytime :
    ComputableInPolyTime (fun x : EndpointInput => scaledTest x.1.1 x.1.2 x.2)
      encEndpointInput encBool :=
  fourCut_polytime.comp scaledGraph_polytime

include hd in
theorem scaledTest_spec :
    scaledTest I O H = true ↔
      Safe (Sum.elim (network I h).free (network I h).paid) (scaledWeight I O H) 4 := by
  change fourCut ⟨I.1,(scaledGraph I O H).edges⟩ = true ↔ _
  rw [fourCut_spec I.1 _ (scaledGraph_valid I O H h)]
  simp only [rawCap_scaledGraph I O H h hd,Safe]

/-- The endpoint list counts crossing labels with their full multiplicity. -/
theorem rawCap_rows {vs : List ℕ} {t : Table} (ht : ValidTable vs t)
    (T : Finset {v // v ∈ vs}) :
    rawCap vs (t.map Prod.snd) T = (edgeCut (endpoints ht) T).card :=
  count_all ht T

/-- Selecting by key before dropping the labels retains precisely the
crossings belonging to the selected set. -/
theorem rawCap_selected {vs : List ℕ} {t : Table} (ht : ValidTable vs t)
    (T : Finset {v // v ∈ vs}) (xs : List ℕ) :
    rawCap vs ((t.filter fun e => decide (e.1 ∈ xs)).map Prod.snd) T =
      (edgeCut (endpoints ht) T ∩ selection t xs).card :=
  count_selected ht T xs

end MAP.Backend
