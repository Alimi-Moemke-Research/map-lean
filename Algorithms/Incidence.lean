/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Components
public import SaturationBackend
public import MAP.Prescribe
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership

/-!
# Computing component incidences and a minimal separator

The first vertex in a row names its component. We compute incidences
in the ambient graph, even if the rows were found after isolating vertices.
The two injectivity conditions below allow us to compare the counts of
confined components before and after decoding.
-/

@[expose] public section
namespace MAP.Backend.Separator

open Finset MAP.Separator MAP.Matching
open Cslib.Combinatorics.HamiltonianAndGallai
open Cslib.Complexity Turing.MultiTapeTM

/-- The fallback is unused for rows obtained from connected components. -/
def rowName (row : List ℕ) : ℕ := row.headD 0

variable (G : Cslib.Complexity.Graph)

def decodeRows (rows : List (List ℕ)) : Finset (Finset {i // i ∈ G.vertices}) :=
  rows.toFinset.image (decodeNames G)

def UniqueRows (rows : List (List ℕ)) : Prop :=
  Set.InjOn rowName ↑rows.toFinset ∧ Set.InjOn (decodeNames G) ↑rows.toFinset

theorem decode_componentRow (xs : List ℕ) {row : List ℕ} (h : row ∈ componentRows G xs) :
    decodeNames G row ∈ inducedCompFinsets G.induced (decodeNames G xs) := by
  rw [← componentRows_spec]
  exact mem_image_of_mem _ (List.mem_toFinset.mpr h)

theorem rowName_mem (xs : List ℕ) {row : List ℕ} (h : row ∈ componentRows G xs) :
    rowName row ∈ G.vertices ∧ rowName row ∈ row := by
  obtain ⟨u,hu⟩ := (mem_inducedCompFinsets_props G.induced _
    (decode_componentRow G xs h)).nonempty
  have hm : rowName row ∈ row := by
    have hu' := (mem_decodeNames _ _).mp hu
    cases row with
    | nil => simp at hu'
    | cons => simp [rowName]
  obtain ⟨p,hp⟩ := componentRows_filter G xs h
  refine ⟨?_,hm⟩
  rw [hp] at hm ⊢
  exact ((mem_scopeNames G xs).mp (List.mem_filter.mp hm).1).1

theorem rowName_inj (xs : List ℕ) {r s : List ℕ} (hr : r ∈ componentRows G xs)
    (hs : s ∈ componentRows G xs) (h : rowName r = rowName s) : r = s := by
  apply decode_row_inj G xs hr hs
  by_contra hne
  have hd := inducedCompFinsets_pairwiseDisjoint G.induced _ _ (decode_componentRow G xs hr)
    _ (decode_componentRow G xs hs) hne
  let v : {i // i ∈ G.vertices} := ⟨rowName r, (rowName_mem G xs hr).1⟩
  have hv : v ∈ decodeNames G r := (mem_decodeNames _ _).mpr (rowName_mem G xs hr).2
  apply disjoint_left.mp hd hv
  rw [mem_decodeNames, show v.val = rowName s from h]
  exact (rowName_mem G xs hs).2

/-- Subfamilies are permitted, for instance after removing a singleton. -/
theorem uniqueRows_of_componentRows (xs : List ℕ) {rows : List (List ℕ)}
    (h : rows ⊆ componentRows G xs) : UniqueRows G rows := by
  constructor
  · intro r hr s hs
    exact rowName_inj G xs (h (List.mem_toFinset.mp hr)) (h (List.mem_toFinset.mp hs))
  · intro r hr s hs
    exact decode_row_inj G xs (h (List.mem_toFinset.mp hr)) (h (List.mem_toFinset.mp hs))

/-- Isolating vertices preserves both the row names and the decoding map. -/
theorem uniqueRows_of_isolate (zs xs : List ℕ) {rows : List (List ℕ)}
    (h : rows ⊆ componentRows (isolate G zs) xs) : UniqueRows G rows :=
  uniqueRows_of_componentRows (isolate G zs) xs h

variable (rows : List (List ℕ)) (ys : List ℕ)

/-- For each named component, list its external neighbours from the separator. -/
def incidenceData : Data :=
  (rows.map rowName, rows.flatMap fun r =>
    ((scopeNames G ys).filter fun a =>
      decide (a ∉ r) && (scopeNames G r).any fun v => G.adjBool a v).map
        fun a => (rowName r, a))

/-- Search using the declared separator vertices in declaration order. -/
def solveRows : List ℕ :=
  solve (incidenceData G rows ys, scopeNames G ys)

theorem incidence_names :
    (incidenceData G rows ys).1.toFinset = rows.toFinset.image rowName := by
  ext
  simp [incidenceData]

theorem incidence_card (hu : UniqueRows G rows) :
    (incidenceData G rows ys).1.toFinset.card = (decodeRows G rows).card := by
  rw [incidence_names, decodeRows, card_image_of_injOn hu.1, card_image_of_injOn hu.2]

/-- Without any coverage assumption, the encoded neighbourhood is exactly
the intersection of the external neighbourhood with the separator. -/
theorem incidence_spec (hu : UniqueRows G rows) {r : List ℕ} (hr : r ∈ rows) :
    neighbourhood (incidenceData G rows ys) (rowName r) =
      (neighborhood G.induced (decodeNames G r) ∩ decodeNames G ys).image Subtype.val := by
  ext a
  simp only [mem_neighbourhood, incidenceData, List.mem_flatMap, List.mem_map, List.mem_filter,
    mem_scopeNames, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    Cslib.Complexity.Graph.adjBool_eq_true_iff, Prod.mk.injEq, mem_image, mem_inter,
    mem_neighborhood, mem_decodeNames, Cslib.Complexity.Graph.induced_adj]
  constructor
  · rintro ⟨s,hs,b,⟨⟨hb,hby⟩,hbs,v,⟨hv,hvs⟩,he⟩,h,rfl⟩
    obtain rfl := hu.1 (List.mem_toFinset.mpr hs) (List.mem_toFinset.mpr hr) h
    exact ⟨⟨b,hb⟩,⟨⟨hbs,⟨v,hv⟩,hvs,he⟩,hby⟩,rfl⟩
  · rintro ⟨b,⟨⟨hbr,v,hvr,he⟩,hby⟩,rfl⟩
    exact ⟨r,hr,b.val,⟨⟨b.property,hby⟩,hbr,v.val,⟨v.property,hvr⟩,he⟩,rfl,rfl⟩

theorem incidence_eq (hu : UniqueRows G rows) {r : List ℕ} (hr : r ∈ rows)
    (hsub : neighborhood G.induced (decodeNames G r) ⊆ decodeNames G ys) :
    neighbourhood (incidenceData G rows ys) (rowName r) =
      (neighborhood G.induced (decodeNames G r)).image Subtype.val := by
  rw [incidence_spec G rows ys hu hr, inter_eq_left.mpr hsub]

theorem scopeNames_toFinset :
    (scopeNames G ys).toFinset = (decodeNames G ys).image Subtype.val := by
  ext i
  rw [List.mem_toFinset, mem_scopeNames, mem_image]
  constructor
  · exact fun ⟨hi,hy⟩ => ⟨⟨i,hi⟩, (mem_decodeNames _ _).mpr hy, rfl⟩
  · rintro ⟨v,hv,rfl⟩
    exact ⟨v.property, (mem_decodeNames _ _).mp hv⟩

/-- The selected components as rows, in their original order. -/
def confinedRows (zs : List ℕ) : List (List ℕ) :=
  let names := leftNames (incidenceData G rows ys) (scopeNames G zs)
  rows.filter fun r => decide (rowName r ∈ names)

theorem confinedRows_sublist (zs : List ℕ) :
    (confinedRows G rows ys zs).Sublist rows := List.filter_sublist

theorem solveRows_sublist :
    (solveRows G rows ys).Sublist (scopeNames G ys) := fold_sublist _ _ _

theorem solveRows_nodup : (solveRows G rows ys).Nodup :=
  (scopeNames_nodup G ys).sublist (solveRows_sublist G rows ys)

theorem solveRows_toFinset :
    (solveRows G rows ys).toFinset = (decodeNames G (solveRows G rows ys)).image Subtype.val := by
  ext i
  rw [List.mem_toFinset, mem_image]
  constructor
  · intro hi
    have h := (mem_scopeNames _ _).mp ((solveRows_sublist G rows ys).subset hi)
    exact ⟨⟨i,h.1⟩, (mem_decodeNames _ _).mpr hi, rfl⟩
  · rintro ⟨v,hv,rfl⟩
    exact (mem_decodeNames _ _).mp hv

theorem solveRows_length :
    (solveRows G rows ys).length = (decodeNames G (solveRows G rows ys)).card := by
  rw [← List.toFinset_card_of_nodup (solveRows_nodup G rows ys), solveRows_toFinset,
    card_image_of_injective _ Subtype.val_injective]

section Coverage

variable (hu : UniqueRows G rows)
    (hsub : ∀ K ∈ decodeRows G rows, neighborhood G.induced K ⊆ decodeNames G ys)
include hu hsub

theorem incidence_subset_iff {r : List ℕ} (hr : r ∈ rows.toFinset)
    (S : Finset {i // i ∈ G.vertices}) :
    neighbourhood (incidenceData G rows ys) (rowName r) ⊆ S.image Subtype.val ↔
      neighborhood G.induced (decodeNames G r) ⊆ S := by
  rw [incidence_eq G rows ys hu (List.mem_toFinset.mp hr) (hsub _ (mem_image_of_mem _ hr)),
    image_subset_image_iff Subtype.val_injective]

theorem confined_card (S : Finset {i // i ∈ G.vertices}) :
    let p := incidenceData G rows ys
    (confined p.1.toFinset (neighbourhood p) (S.image Subtype.val)).card =
      (confined (decodeRows G rows) (neighborhood G.induced) S).card := by
  dsimp only
  rw [confined, confined, incidence_names, decodeRows, filter_image, filter_image,
    card_image_of_injOn (hu.1.mono (coe_subset.mpr (filter_subset _ _))),
    card_image_of_injOn (hu.2.mono (coe_subset.mpr (filter_subset _ _)))]
  exact congrArg Finset.card (filter_congr fun _ hr => incidence_subset_iff G rows ys hu hsub hr S)

theorem confinedRows_spec (zs : List ℕ) :
    decodeRows G (confinedRows G rows ys zs) =
      confined (decodeRows G rows) (neighborhood G.induced) (decodeNames G zs) := by
  rw [decodeRows, confined, decodeRows, filter_image]
  apply congrArg (Finset.image (decodeNames G))
  ext r
  simp only [confinedRows, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, mem_filter]
  refine and_congr_right fun hr => ?_
  rw [← List.mem_toFinset, leftNames_spec, confined, mem_filter, incidence_names,
    scopeNames_toFinset, and_iff_right (mem_image_of_mem rowName (List.mem_toFinset.mpr hr))]
  exact incidence_subset_iff G rows ys hu hsub (List.mem_toFinset.mpr hr) _

theorem confinedRows_length (zs : List ℕ) (hd : rows.Nodup) :
    (confinedRows G rows ys zs).length =
      (confined (decodeRows G rows) (neighborhood G.induced) (decodeNames G zs)).card := by
  have hs := confinedRows_sublist G rows ys zs
  have ht : (confinedRows G rows ys zs).toFinset ⊆ rows.toFinset := by
    intro r hr
    exact List.mem_toFinset.mpr (hs.subset (List.mem_toFinset.mp hr))
  rw [← confinedRows_spec G rows ys hu hsub zs, decodeRows,
    card_image_of_injOn (hu.2.mono (coe_subset.mpr ht)), List.toFinset_card_of_nodup (hd.sublist hs)]

end Coverage

/-- Correctness on an arbitrary family of distinctly named components.
All smaller sets in the minimality test correspond to subsets of declared
separator vertices, so decoding preserves the strict inequalities. -/
theorem solveRows_spec (hu : UniqueRows G rows)
    {D : Finset (Finset {i // i ∈ G.vertices})} {A : Finset {i // i ∈ G.vertices}}
    (hD : decodeRows G rows = D) (hA : decodeNames G ys = A)
    (hB : A.Nonempty) (hcard : A.card ≤ D.card)
    (hsub : ∀ K ∈ D, neighborhood G.induced K ⊆ A)
    (hne : ∀ K ∈ D, (neighborhood G.induced K).Nonempty) :
    decodeNames G (solveRows G rows ys) ⊆ A ∧
      Minimal D (neighborhood G.induced) (decodeNames G (solveRows G rows ys)) := by
  subst D A
  let p := incidenceData G rows ys
  let B := scopeNames G ys
  have hb : B.toFinset.Nonempty := by
    rw [scopeNames_toFinset, image_nonempty]
    exact hB
  have hc : B.toFinset.card ≤ p.1.toFinset.card := by
    rw [scopeNames_toFinset, card_image_of_injective _ Subtype.val_injective,
      incidence_card G rows ys hu]
    exact hcard
  have hd : ∀ d ∈ p.1.toFinset, neighbourhood p d ⊆ B.toFinset ∧
      (neighbourhood p d).Nonempty := by
    rw [incidence_names]
    intro d hd
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hd
    have hK : decodeNames G r ∈ decodeRows G rows := mem_image_of_mem _ hr
    rw [incidence_eq G rows ys hu (List.mem_toFinset.mp hr) (hsub _ hK), scopeNames_toFinset]
    exact ⟨image_subset_image (hsub _ hK), (hne _ hK).image _⟩
  have h := solve_spec p B hb hc (fun d hd' => (hd d hd').1) (fun d hd' => (hd d hd').2)
  change (solveRows G rows ys).toFinset ⊆ (scopeNames G ys).toFinset ∧
    Minimal p.1.toFinset (neighbourhood p) (solveRows G rows ys).toFinset at h
  rw [solveRows_toFinset, scopeNames_toFinset, image_subset_image_iff Subtype.val_injective] at h
  refine ⟨h.1, h.2.nonempty.of_image, ?_, ?_⟩
  · have hl := h.2.large
    rw [card_image_of_injective _ Subtype.val_injective, confined_card G rows ys hu hsub] at hl
    exact hl
  · intro S hS hlt
    have hs := h.2.smaller (S.image Subtype.val) (hS.image _)
      ⟨image_subset_image hlt.1, fun ht => hlt.2 ((image_subset_image_iff Subtype.val_injective).mp ht)⟩
    rw [card_image_of_injective _ Subtype.val_injective, confined_card G rows ys hu hsub] at hs
    exact hs

section Time

@[fun_prop] theorem rowName_polytime : ComputableInPolyTime rowName encNames encNat := by
  unfold rowName
  fun_prop

abbrev encRows := encList encNames

@[fun_prop] theorem incidenceData_polytime :
    ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × List (List ℕ)) × List ℕ =>
      incidenceData p.1.1 p.1.2 p.2)
      (encProd (encProd encGraph encRows) encNames) encData := by
  unfold incidenceData
  fun_prop

@[fun_prop] theorem solveRows_polytime :
    ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × List (List ℕ)) × List ℕ =>
      solveRows p.1.1 p.1.2 p.2)
      (encProd (encProd encGraph encRows) encNames) encNames := by
  unfold solveRows
  exact solve_polytime.comp (incidenceData_polytime.prod (by fun_prop))

@[fun_prop] theorem confinedRows_polytime :
    ComputableInPolyTime (fun p : ((Cslib.Complexity.Graph × List (List ℕ)) × List ℕ) × List ℕ =>
      confinedRows p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd encGraph encRows) encNames) encNames) encRows := by
  have base : ComputableInPolyTime (fun x : List (List ℕ) × List ℕ =>
      x.1.filter fun r => decide (rowName r ∈ x.2))
      (encProd encRows encNames) encRows := by fun_prop
  have hp := ComputableInPolyTime.fst (encProd (encProd encGraph encRows) encNames) encNames
  have hz := ComputableInPolyTime.snd (encProd (encProd encGraph encRows) encNames) encNames
  have hl := leftNames_polytime.comp
    ((incidenceData_polytime.comp hp).prod
      (scopeNames_polytime.comp (hp.fst'.fst'.prod hz)))
  exact base.comp (hp.fst'.snd'.prod hl)

end Time

end MAP.Backend.Separator
