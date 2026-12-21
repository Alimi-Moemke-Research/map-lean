/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FlexEndpoint
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership

/-!
# Appendix B. Selecting a confined component and its matching edge

Compute the separator and all flags that expose its vertices. A component
row is eligible if a passing free label has one endpoint in the separator
and the other in the row. The matching assignment then certifies that the
chosen row is confined to the separator.
-/

@[expose] public section
namespace MAP.Backend.Saving

open Finset MAP.Separator MAP.Matching MAP.Flexibility MAP.Endpoint
open Cslib.Combinatorics.HamiltonianAndGallai
open Cslib.Complexity Turing.MultiTapeTM

/-- Test the two orientations of a free pair. -/
def straddles (B K : List ℕ) (v : ℕ) : Bool :=
  decide ((sideName v false ∈ B ∧ sideName v true ∈ K) ∨
    (sideName v true ∈ B ∧ sideName v false ∈ K))

def accepts (t : Table) (B flags K : List ℕ) : Bool :=
  t.any fun f => decide (f.1 ∈ flags) && straddles B K f.2.1

variable (I : Input) (A : List ℕ)

def winningKeys : List ℕ :=
  passingFlags (endpointGraph I A []) 0 (endpointCandidates I A [])

def eligibleRows : List (List ℕ) :=
  let J := endpointGraph I A []
  let B := chargeF J 0
  let flags := winningKeys I A
  (chargeRows J 0).filter (accepts I.2.1 B flags)

def chooseShore : List ℕ := (eligibleRows I A).headD []

@[fun_prop] theorem straddles_polytime :
    ComputableInPolyTime (fun x : (List ℕ × List ℕ) × ℕ => straddles x.1.1 x.1.2 x.2)
      (encProd (encProd encNames encNames) encNat) encBool := by
  unfold straddles
  fun_prop

@[fun_prop] theorem accepts_polytime :
    ComputableInPolyTime (fun x : ((Table × List ℕ) × List ℕ) × List ℕ =>
      accepts x.1.1.1 x.1.1.2 x.1.2 x.2)
      (encProd (encProd (encProd encTable encNames) encNames) encNames) encBool := by
  let enc := encProd (encProd (encProd encTable encNames) encNames) encNames
  have hi := ComputableInPolyTime.id' (encIn := enc)
  have hp := ComputableInPolyTime.fst enc encRow
  have hf := ComputableInPolyTime.snd enc encRow
  have hm := ComputableInPolyTime.decide_mem hp.fst'.snd' hf.fst'
  have hs := straddles_polytime.comp ((hp.fst'.fst'.snd'.prod hp.snd').prod hf.snd'.fst')
  exact ComputableInPolyTime.anyWithInput
    (test := fun (x : ((Table × List ℕ) × List ℕ) × List ℕ) (f : Row) =>
      decide (f.1 ∈ x.1.2) && straddles x.1.1.2 x.2 f.2.1)
    hi.fst'.fst'.fst' (ComputableInPolyTime.bool_and' hm hs)

private theorem data_polytime :
    ComputableInPolyTime (fun x : Input × List ℕ => (endpointGraph x.1 x.2 [],(0 : ℕ)))
      (encProd encInput encNames) (encProd encGraph encNat) := by
  have hg := endpointGraph_polytime.comp (g := fun x => (x,[]))
    (encIn := encProd encInput encNames)
    (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const []))
  exact hg.prod (ComputableInPolyTime.const 0)

@[fun_prop] theorem winningKeys_polytime :
    ComputableInPolyTime (fun x : Input × List ℕ => winningKeys x.1 x.2)
      (encProd encInput encNames) encNames := by
  have hc := endpointCandidates_polytime.comp (g := fun x => (x,[]))
    (encIn := encProd encInput encNames)
    (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const []))
  have hw := passingFlags_polytime.comp (data_polytime.prod hc)
  exact hw

@[fun_prop] theorem eligibleRows_polytime :
    ComputableInPolyTime (fun x : Input × List ℕ => eligibleRows x.1 x.2)
      (encProd encInput encNames) (encList encNames) := by
  let enc := encProd encInput encNames
  have hi := ComputableInPolyTime.id' (encIn := enc)
  have hp := ComputableInPolyTime.fst enc encNames
  have hr := ComputableInPolyTime.snd enc encNames
  have ht := ((hi.fst'.snd'.fst'.prod (chargeF_polytime.comp data_polytime)).prod
    winningKeys_polytime).comp hp
  have htest := accepts_polytime.comp (ht.prod hr)
  have hrows := chargeRows_polytime.comp data_polytime
  dsimp only [Function.comp_def] at htest hrows
  have hc := ComputableInPolyTime.filterWithInput
    (test := fun (x : Input × List ℕ) => accepts x.1.2.1 (chargeF (endpointGraph x.1 x.2 []) 0)
      (winningKeys x.1 x.2))
    hrows htest
  unfold eligibleRows
  exact hc

@[fun_prop] theorem chooseShore_polytime :
    ComputableInPolyTime (fun x : Input × List ℕ => chooseShore x.1 x.2)
      (encProd encInput encNames) encNames := by
  unfold chooseShore
  fun_prop

-- The endpoint type is an option over a subtype of a sum of table subtypes.
set_option synthInstance.maxSize 512

variable (h : Valid I) (hm : (network I h).FreeMatching)

private noncomputable abbrev raw (T : Finset (Entry I.2.1)) : Cslib.Complexity.Graph :=
  ⟨endpointNames I A,endpointEdges I A T⟩

include h in
private theorem initial_eq : endpointGraph I A [] = raw I A ∅ := by
  rw [endpointGraph_spec I A [] h,show selection I.2.1 [] = ∅ by ext; simp]

private noncomputable def points (xs : List ℕ) : Finset (EndpointPoint I A h) :=
  (decodeNames (raw I A ∅) xs).map (endpointEquiv I A h hm).symm.toEmbedding

private theorem mem_points (xs : List ℕ) (p : EndpointPoint I A h) :
    p ∈ points I A h hm xs ↔ pointName I A h p ∈ xs := by
  rw [points,mem_map_equiv]
  exact mem_decodeNames (raw I A ∅) xs (u := endpointEquiv I A h hm p)

private noncomputable def family : Finset (Finset (EndpointPoint I A h)) :=
  (chargeRows (endpointGraph I A []) 0).toFinset.image (points I A h hm)

private noncomputable def chosen : Finset (EndpointPoint I A h) :=
  points I A h hm (chargeF (endpointGraph I A []) 0)

private theorem raw_adj (T : Finset (Entry I.2.1)) (x y : EndpointVertex I A) :
    (endpointFamily I A T).Adj x y ↔
      (graph (network I h) (decodeBlocks I A h) hm (rowOrientation I h hm) T).Adj
        ((endpointEquiv I A h hm).symm x) ((endpointEquiv I A h hm).symm y) := by
  obtain ⟨p,rfl⟩ := (endpointEquiv I A h hm).surjective x
  obtain ⟨q,rfl⟩ := (endpointEquiv I A h hm).surjective y
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  exact endpointEdges_adj I A h hm T p q

private theorem charge_spec (hA : (decodeBlocks I A h).Nonempty)
    (hf : (network I h).Feasible univ)
    (hn : ¬ IsFactorCritical (graph (network I h) (decodeBlocks I A h) hm
      (rowOrientation I h hm) ∅)) :
    ChargeSet (graph (network I h) (decodeBlocks I A h) hm (rowOrientation I h hm) ∅)
      (matching (network I h) (decodeBlocks I A h)) none (family I A h hm) (chosen I A h hm) := by
  let e := (endpointEquiv I A h hm).symm
  let r : EndpointVertex I A := ⟨0,root_mem_endpointNames I A⟩
  have hr : e r = none := (endpointEquiv I A h hm).symm_apply_apply none
  have hn' : ¬ IsFactorCritical (endpointFamily I A ∅) :=
    fun ht => hn (Renumber.critical e (raw_adj I A h hm ∅) ht)
  have hc' := chargeData_spec (raw I A ∅) r (endpointFamily_connected I A h hm hA hf ∅)
    hn' (endpointMatching_ok I A h hm ∅) (endpointMatching_card I A h hm)
    (endpointMatching_root I A h hm)
  have hroot : e r ∉ matchedFinset (matching (network I h) (decodeBlocks I A h)) := by
    rw [hr]
    exact matching_misses_root _ _
  have ht := Renumber.charge e (raw_adj I A h hm ∅) (r := r)
    (matching_ok (network I h) (decodeBlocks I A h) hm (rowOrientation I h hm) ∅)
    (matching_card _ _) hroot hc'
  simp only [hr,chargeData,Separator.decodeRows,image_image,Function.comp_def] at ht
  simp only [family,chosen,points,initial_eq I A h]
  exact ht

private theorem win_iff (j : Entry I.2.1) :
    j.val.1 ∈ winningKeys I A ↔
      gallaiD (graph (network I h) (decodeBlocks I A h) hm (rowOrientation I h hm) ∅) ∪
        chosen I A h hm ⊆
      gallaiD (graph (network I h) (decodeBlocks I A h) hm (rowOrientation I h hm) {j}) := by
  let e := (endpointEquiv I A h hm).symm
  let r : EndpointVertex I A := ⟨0,root_mem_endpointNames I A⟩
  have he := chargeGain_iff (raw I A ∅) r (endpointEdges I A {j})
    (endpointMatching_ok I A h hm ∅) (endpointMatching_card I A h hm)
    (endpointEdges_mono I A h hm (empty_subset _))
  have hj : endpointGraph I A [j.val.1] = raw I A {j} := by
    rw [endpointGraph_spec I A _ h,selection_flag I [] h,
      show selection I.2.1 [] = ∅ by ext; simp]
    rfl
  rw [← Renumber.gallaiD_map e (raw_adj I A h hm ∅),
    ← Renumber.gallaiD_map e (raw_adj I A h hm {j}),
    chosen,points,← map_union,map_subset_map,winningKeys,mem_passingFlags,initial_eq I A h]
  constructor
  · rintro ⟨J,hJ,hg⟩
    obtain ⟨_,rfl⟩ := (mem_endpointCandidates I A []).mp hJ
    rw [hj] at hg
    exact he.mp hg
  · intro hg
    refine ⟨_,(mem_endpointCandidates I A []).mpr ⟨key_mem j,rfl⟩,?_⟩
    rw [hj]
    exact he.mpr hg

private theorem straddles_iff (xs : List ℕ) (j : Entry I.2.1) :
    straddles (chargeF (endpointGraph I A []) 0) xs j.val.2.1 = true ↔
      ∃ b ∈ chosen I A h hm, ∃ u ∈ points I A h hm xs,
        s(b,u) ∈ matching (network I h) (decodeBlocks I A h) ∧
        tag (network I h) (decodeBlocks I A h) b = some (.inl j) := by
  let B := chargeF (endpointGraph I A []) 0
  have inactive (t : Bool) (ht : sideName j.val.2.1 t ∈ B) :
      Sum.inl j ∉ decodeBlocks I A h := by
    have hv : sideName j.val.2.1 t ∈ endpointNames I A :=
      chargeF_subset (endpointGraph I A []) 0 ht
    obtain ⟨v,hv,hs⟩ := List.mem_flatMap.mp
      ((List.mem_cons.mp hv).resolve_left (sideName_ne_zero _ _))
    obtain ⟨_,hs⟩ := mem_sideNames.mp hs
    obtain ⟨he,_⟩ := sideName_eq.mp hs
    have hout := of_decide_eq_true (List.mem_filter.mp hv).2
    exact fun hmem => hout (he ▸ (show j.val.2.1 ∈ A from (mem_decodeBlocks I A h).mp hmem))
  rw [straddles,decide_eq_true_eq]
  constructor
  · rintro (⟨hb,hu⟩ | ⟨hb,hu⟩)
    · let c : Inactive (network I h) (decodeBlocks I A h) := ⟨.inl j,inactive false hb⟩
      exact ⟨some (c,false),(mem_points I A h hm _ _).mpr hb,
        some (c,true),(mem_points I A h hm _ _).mpr hu,pair_mem _ _ c,rfl⟩
    · let c : Inactive (network I h) (decodeBlocks I A h) := ⟨.inl j,inactive true hb⟩
      exact ⟨some (c,true),(mem_points I A h hm _ _).mpr hb,
        some (c,false),(mem_points I A h hm _ _).mpr hu,by rw [Sym2.eq_swap]; exact pair_mem _ _ c,
        rfl⟩
  · rintro ⟨b,hb,u,hu,hbu,hj⟩
    obtain ⟨c,_,he⟩ := mem_image.mp hbu
    rw [chosen,mem_points] at hb
    rw [mem_points] at hu
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have he : c.val = .inl j := Option.some.inj hj
      rw [pointName,he] at hb hu
      exact .inl ⟨hb,hu⟩
    · have he : c.val = .inl j := Option.some.inj hj
      rw [pointName,he] at hb hu
      exact .inr ⟨hb,hu⟩

private theorem accepts_iff (xs : List ℕ) :
    accepts I.2.1 (chargeF (endpointGraph I A []) 0) (winningKeys I A) xs = true ↔
      ∃ b ∈ chosen I A h hm, ∃ u ∈ points I A h hm xs,
        s(b,u) ∈ matching (network I h) (decodeBlocks I A h) ∧
        ∃ j : Entry I.2.1, tag (network I h) (decodeBlocks I A h) b = some (.inl j) ∧
        gallaiD (graph (network I h) (decodeBlocks I A h) hm (rowOrientation I h hm) ∅) ∪
          chosen I A h hm ⊆
        gallaiD (graph (network I h) (decodeBlocks I A h) hm (rowOrientation I h hm) {j}) := by
  simp only [accepts,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨f,hf,hg,hs⟩
    let j : Entry I.2.1 := ⟨f,hf⟩
    obtain ⟨b,hb,u,hu,hbu,hj⟩ := (straddles_iff I A h hm xs j).mp hs
    exact ⟨b,hb,u,hu,hbu,j,hj,(win_iff I A h hm j).mp hg⟩
  · rintro ⟨b,hb,u,hu,hbu,j,hj,hg⟩
    exact ⟨j.val,j.property,(win_iff I A h hm j).mpr hg,
      (straddles_iff I A h hm xs j).mpr ⟨b,hb,u,hu,hbu,hj⟩⟩

/-- The exposure construction works for the particular charge set
computed by the saturation tests. -/
private theorem witness {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq F] [DecidableEq E]
    (G : Network V F E) (C : Finset G.Block) (hg : G.FreeMatching) (o : Orientation G)
    {D : Finset (Finset (Point G C))} {B : Finset (Point G C)}
    (hc : ChargeSet (graph G C hg o ∅) (matching G C) none D B) :
    ∃ K ∈ D, ∃ b ∈ B, ∃ u ∈ K,
      s(b,u) ∈ matching G C ∧ ∃ j : F, tag G C b = some (.inl j) ∧
        gallaiD (graph G C hg o ∅) ∪ B ⊆ gallaiD (graph G C hg o {j}) := by
  have hM := matching_ok G C hg o ∅
  have hone := matching_card G C
  obtain ⟨b,hb,u,z,hbu,hbz,_,_,hout,hnew⟩ :=
    choose_exposure hM hone (matching_misses_root G C)
      hc.components hc.avoids hc.separator hc.minimal
  obtain ⟨f,hf⟩ := hc.assignment
  let K := (f ⟨b,hb⟩).val
  have hK := (f ⟨b,hb⟩).property
  obtain ⟨v,hv,he⟩ := hf ⟨b,hb⟩
  have hu : u ∈ K := (edgeMatching_eq_of_mk_mem hM hbu he).symm ▸ hv
  have huz : u ≠ z := fun h => hout (mem_biUnion.mpr ⟨K,hK,h ▸ hu⟩)
  have ht := separator_inflexible G C hg o (hc.separator hb)
  obtain ⟨j,hj⟩ : ∃ j : F, tag G C b = some (.inl j) := by
    rcases heq : tag G C b with _ | (j|v)
    · rw [heq] at ht; exact (ht trivial).elim
    · exact ⟨j,rfl⟩
    · rw [heq] at ht; exact (ht trivial).elim
  have hle := monotone G C hg o (empty_subset ({j} : Finset F))
  have hflex : flexible G {j} (tag G C b) := by rw [hj]; exact mem_singleton_self j
  have hadj := shift G C hg o {j} (matching_tag G C hbu) hflex (hle hbz) huz
  exact ⟨K,(mem_filter.mp hK).1,b,hb,u,hu,hbu,j,hj,
    union_subset (gallaiD_mono_near hle hM hone) (hnew _ hle hadj)⟩

private theorem confined_of_mate {V : Type} [Fintype V] [DecidableEq V]
    {J : SimpleGraph V} [DecidableRel J.Adj] {D : Finset (Finset V)} {B K : Finset V}
    {M : Finset (Sym2 V)} {r b u : V}
    (hc : ChargeSet J M r D B) (hM : IsEdgeMatching J M)
    (hK : K ∈ D) (hb : b ∈ B) (hu : u ∈ K) (hbu : s(b,u) ∈ M) :
    K ∈ confined D (neighborhood J) B := by
  obtain ⟨f,hf⟩ := hc.assignment
  let L := (f ⟨b,hb⟩).val
  have hL := (f ⟨b,hb⟩).property
  obtain ⟨v,hv,he⟩ := hf ⟨b,hb⟩
  have huL : u ∈ L := (edgeMatching_eq_of_mk_mem hM hbu he).symm ▸ hv
  have heq : K = L := by
    by_contra hn
    exact disjoint_left.mp (MAP.Gallai.pairwise_components J _ (hc.components hK)
      (hc.components (mem_filter.mp hL).1) hn) hu huL
  exact heq.symm ▸ hL

theorem chooseShore_spec (hA : (decodeBlocks I A h).Nonempty)
    (hf : (network I h).Feasible univ)
    (hn : ¬ IsFactorCritical (graph (network I h) (decodeBlocks I A h) hm
      (rowOrientation I h hm) ∅)) :
    let G := network I h
    let C := decodeBlocks I A h
    let J := graph G C hm (rowOrientation I h hm)
    ∃ D B, ChargeSet (J ∅) (matching G C) none D B ∧
      ∃ K ∈ confined D (neighborhood (J ∅)) B,
        (∀ p, pointName I A h p ∈ chooseShore I A ↔ p ∈ K) ∧
        ∃ b ∈ B, ∃ u ∈ K, s(b,u) ∈ matching G C ∧
          ∃ j : Entry I.2.1, tag G C b = some (.inl j) ∧
            gallaiD (J ∅) ∪ B ⊆ gallaiD (J {j}) := by
  have hc := charge_spec I A h hm hA hf hn
  have hne : eligibleRows I A ≠ [] := by
    obtain ⟨K,hK,hpair⟩ := witness _ _ _ _ hc
    obtain ⟨xs,hxs,rfl⟩ := mem_image.mp hK
    exact List.ne_nil_of_mem (a := xs) (List.mem_filter.mpr
      ⟨List.mem_toFinset.mp hxs,(accepts_iff I A h hm xs).mpr hpair⟩)
  have hmem : chooseShore I A ∈ eligibleRows I A := by
    unfold chooseShore
    cases he : eligibleRows I A with
    | nil => exact (hne he).elim
    | cons => exact List.mem_cons_self
  obtain ⟨hrow,hpass⟩ := List.mem_filter.mp hmem
  obtain ⟨b,hb,u,hu,hbu,hgain⟩ := (accepts_iff I A h hm _).mp hpass
  have hK : points I A h hm (chooseShore I A) ∈ family I A h hm :=
    mem_image_of_mem _ (List.mem_toFinset.mpr hrow)
  exact ⟨_,_,hc,_,confined_of_mate hc (matching_ok _ _ _ _ _) hK hb hu hbu,
    fun p => (mem_points I A h hm _ p).symm,b,hb,u,hu,hbu,hgain⟩

end MAP.Backend.Saving
