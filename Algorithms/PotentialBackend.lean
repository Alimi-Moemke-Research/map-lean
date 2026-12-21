/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Expansion
public import BlockBackend
public import BlockExpansion
public import EndpointBackend
public import MAP.EarPayment
public import MAP.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership

/-!
# Computing the ear potential and testing payment

Count distinct inactive vertices in the original graph and all inactive
positions in the expansion. The matching query isolates every position
whose projection is active. The resulting potential is also computed
directly from an input table and a list of active block names.
-/

@[expose] public section
namespace MAP.Backend

open Finset MAP.Backend.Separator MAP.Matching
open Cslib.Combinatorics.HamiltonianAndGallai
open Cslib.Complexity Turing.MultiTapeTM

variable (G : Cslib.Complexity.Graph) (ys A : List ℕ)

/-- Original vertices outside A are counted once each. -/
def inactiveCount : ℕ :=
  (G.distinctVertices.filter fun v => decide (v ∉ A)).length

/-- All representatives of an active vertex are removed by the query. -/
def activePositions : List ℕ :=
  (List.range ys.length).filter fun i => decide (nameAt ys i ∈ A)

/-- Repeated projections still count as distinct positions. -/
def inactivePositions : List ℕ :=
  (List.range ys.length).filter fun i => decide (nameAt ys i ∉ A)

def inactiveSet : Finset {i // i ∈ (twinGraph G ys).vertices} :=
  univ.filter fun u => nameAt ys u.val ∉ A

def earPotential : ℕ :=
  inactiveCount G A + (inactivePositions ys A).length -
    sizeAfter (twinGraph G ys) (activePositions ys A)

/-- The list B is the proposed new active set and t counts the
internal blocks of the ear. The comparison uses unary subtraction. -/
def paymentTest (B : List ℕ) (t : ℕ) : Bool :=
  decide (earPotential G ys B + (t + 1) - earPotential G ys A = 0)

theorem inactiveCount_spec :
    inactiveCount G A = Fintype.card {v // v ∈ G.vertices} - (decodeNames G A).card := by
  let xs := G.distinctVertices.filter fun v => decide (v ∉ A)
  have he : decodeNames G xs = univ \ decodeNames G A := by
    ext v
    simp [xs,Graph.mem_distinctVertices,v.property]
  have hs : xs ⊆ G.vertices := by
    intro v hv
    exact Graph.mem_distinctVertices.mp (List.mem_filter.mp hv).1
  change xs.length = _
  rw [← decodeNames_card G (G.nodup_distinctVertices.filter _) hs,he,
    card_sdiff_of_subset (subset_univ _),card_univ]

@[simp] theorem mem_activePositions {i : ℕ} :
    i ∈ activePositions ys A ↔ i < ys.length ∧ nameAt ys i ∈ A := by
  simp [activePositions]

@[simp] theorem mem_inactivePositions {i : ℕ} :
    i ∈ inactivePositions ys A ↔ i < ys.length ∧ nameAt ys i ∉ A := by
  simp [inactivePositions]

@[simp] theorem mem_inactiveSet {u : {i // i ∈ (twinGraph G ys).vertices}} :
    u ∈ inactiveSet G ys A ↔ nameAt ys u.val ∉ A := by
  simp [inactiveSet]

theorem inactivePositions_spec :
    decodeNames (twinGraph G ys) (inactivePositions ys A) = inactiveSet G ys A := by
  ext u
  rw [mem_decodeNames, mem_inactivePositions, mem_inactiveSet]
  exact and_iff_right ((twinGraph_vertex G ys).mp u.property)

theorem inactivePositions_length :
    (inactivePositions ys A).length = (inactiveSet G ys A).card := by
  rw [← inactivePositions_spec]
  exact (decodeNames_card _ (List.nodup_range.filter _) List.filter_sublist.subset).symm

/-- Isolating names computes the matching number on the complement. -/
theorem sizeAfter_eq_induce (S : Finset {v // v ∈ G.vertices})
    (hS : ∀ v, v ∈ S ↔ v.val ∉ A) :
    sizeAfter G A = maxMatchingSize (G.induced.induce (S : Set _)) :=
  (afterEdges_card G A).symm.trans (matchingAfter_maxOn G A S hS).card_induce

theorem inactiveMatching_spec :
    sizeAfter (twinGraph G ys) (activePositions ys A) =
      maxMatchingSize ((twinGraph G ys).induced.induce (inactiveSet G ys A : Set _)) := by
  apply sizeAfter_eq_induce
  intro u
  rw [mem_inactiveSet,mem_activePositions,and_iff_right ((twinGraph_vertex G ys).mp u.property)]

/-- The encoded potential agrees with the matching potential even for
lists with duplicate active names or duplicate expansion names. -/
theorem earPotential_spec :
    earPotential G ys A = potential (twinGraph G ys).induced (inactiveSet G ys A)
      (Fintype.card {v // v ∈ G.vertices} - (decodeNames G A).card) := by
  rw [earPotential,inactiveCount_spec,inactivePositions_length G,inactiveMatching_spec,potential]

theorem paymentTest_iff (B : List ℕ) (t : ℕ) :
    paymentTest G ys A B t = true ↔ earPotential G ys B + (t + 1) ≤ earPotential G ys A := by
  rw [paymentTest,decide_eq_true_eq,Nat.sub_eq_zero_iff_le]

theorem paymentTest_spec (B : List ℕ) (t : ℕ) :
    paymentTest G ys A B t = true ↔
      potential (twinGraph G ys).induced (inactiveSet G ys B)
        (Fintype.card {v // v ∈ G.vertices} - (decodeNames G B).card) + (t + 1) ≤
      potential (twinGraph G ys).induced (inactiveSet G ys A)
        (Fintype.card {v // v ∈ G.vertices} - (decodeNames G A).card) := by
  rw [paymentTest_iff,earPotential_spec,earPotential_spec]

section Blocks

variable (I : Input) (A : List ℕ)

/-- Potential of the computed expansion, with A listing active block names. -/
def blockPotential (I : Input) (A : List ℕ) : ℕ :=
  earPotential (blockGraph I) (expansionNames (blockGraph I)) A

def blockPaymentTest (I : Input) (A B : List ℕ) (t : ℕ) : Bool :=
  paymentTest (blockGraph I) (expansionNames (blockGraph I)) A B t

variable (h : Valid I) (hm : (network I h).FreeMatching)

/-- On a free matching, decoding block names agrees with the vertex
subtype of the encoded block graph. -/
theorem decodeBlocks_map :
    (decodeBlocks I A h).map (blockEquiv I h hm).symm.toEmbedding = decodeNames (blockGraph I) A := by
  ext u
  rw [mem_map,mem_decodeNames]
  constructor
  · rintro ⟨b,hb,rfl⟩
    exact (mem_decodeBlocks I A h).mp hb
  · intro hu
    refine ⟨blockEquiv I h hm u,?_,(blockEquiv I h hm).symm_apply_apply u⟩
    rwa [mem_decodeBlocks,representative_blockEquiv]

include hm in
theorem inactiveCount_blocks :
    inactiveCount (blockGraph I) A = Fintype.card (network I h).Block - (decodeBlocks I A h).card := by
  rw [inactiveCount_spec,← decodeBlocks_map I A h hm,card_map,Fintype.card_congr (blockEquiv I h hm)]

theorem decodeBlocks_append_names (B : List ℕ) :
    decodeBlocks I (A ++ B) h = decodeBlocks I A h ∪ decodeBlocks I B h := by
  ext
  simp

variable (hi : (network I h).IsInstance)

theorem inactiveSet_blocks :
    inactiveSet (blockGraph I) (expansionNames (blockGraph I)) A =
      univ.filter fun u : Rep I => repBlock I h hi u ∉ decodeBlocks I A h := by
  have hm (u : Rep I) :
      u ∈ univ.filter (fun x : Rep I => repBlock I h hi x ∉ decodeBlocks I A h) ↔
        nameAt (expansionNames (blockGraph I)) u.val ∉ A := by
    simp [mem_decodeBlocks,repBlock_name]
  exact Finset.ext fun u => (mem_inactiveSet _ _ _).trans (hm u).symm

/-- Equality with the remaining cost used by the labelled ear iteration. -/
theorem blockPotential_spec :
    blockPotential I A = Network.remainingCost (expansionGraph (blockGraph I)).induced
      (repBlock I h hi) (decodeBlocks I A h) := by
  rw [blockPotential,earPotential_spec,inactiveSet_blocks I A h hi,
    ← decodeBlocks_map I A h hi.2.1,card_map,Fintype.card_congr (blockEquiv I h hi.2.1)]
  rfl

theorem blockPaymentTest_iff (B : List ℕ) (t : ℕ) :
    blockPaymentTest I A B t = true ↔ blockPotential I B + (t + 1) ≤ blockPotential I A :=
  paymentTest_iff _ _ _ _ _

theorem blockPaymentTest_spec (B : List ℕ) (t : ℕ) :
    blockPaymentTest I A B t = true ↔
      Network.remainingCost (expansionGraph (blockGraph I)).induced
        (repBlock I h hi) (decodeBlocks I B h) + (t + 1) ≤
      Network.remainingCost (expansionGraph (blockGraph I)).induced
        (repBlock I h hi) (decodeBlocks I A h) := by
  rw [blockPaymentTest_iff,blockPotential_spec I B h hi,blockPotential_spec I A h hi]

/-- A proposed ear supplies the list of visited block names. -/
theorem blockPaymentTest_append (L : List ℕ) :
    blockPaymentTest I A (A ++ L) L.length = true ↔
      Network.remainingCost (expansionGraph (blockGraph I)).induced
        (repBlock I h hi) (decodeBlocks I A h ∪ decodeBlocks I L h) + (L.length + 1) ≤
      Network.remainingCost (expansionGraph (blockGraph I)).induced
        (repBlock I h hi) (decodeBlocks I A h) := by
  rw [blockPaymentTest_spec I A h hi,decodeBlocks_append_names]


/-- The test on the names of the visited blocks is exactly the
inequality in the definition of a paying step. -/
theorem blockPaymentTest_ear
    (L : List (MAP.Endpoint.Inactive (network I h) (decodeBlocks I A h) × Bool)) :
    let ns := L.map fun x => (representative I h x.1.val).val
    blockPaymentTest I A (A ++ ns) L.length = true ↔
      Network.remainingCost (expansionGraph (blockGraph I)).induced (repBlock I h hi)
        (decodeBlocks I A h ∪ (L.map fun x => x.1.val).toFinset) + (L.length + 1) ≤
      Network.remainingCost (expansionGraph (blockGraph I)).induced
        (repBlock I h hi) (decodeBlocks I A h) := by
  let ns := L.map fun x => (representative I h x.1.val).val
  have he : decodeBlocks I ns h = (L.map fun x => x.1.val).toFinset := by
    ext b
    simp only [mem_decodeBlocks,ns,List.mem_toFinset,List.mem_map,
      (representative_injective I h hi.2.1).eq_iff]
  dsimp only
  rw [blockPaymentTest_spec I A h hi,decodeBlocks_append_names,he]

include hm in
theorem decodeBlocks_one (r : (network I h).Block) :
    decodeBlocks I [(representative I h r).val] h = {r} := by
  ext b
  rw [mem_decodeBlocks,List.mem_singleton,mem_singleton]
  exact (representative_injective I h hm).eq_iff

include hi in
/-- The initial potential for a single active block uses the computed
copy count. In particular, multiple copies of the root are all removed. -/
theorem blockPotential_initial (r : (network I h).Block) :
    2 * blockPotential I [(representative I h r).val] + 3 ≤
      3 * Fintype.card (network I h).Block + descentCost (blockGraph I) := by
  obtain ⟨fc,hs,_,hsize,_⟩ := computed_block_expansion I h hi
  let S := univ.filter fun u : Rep I => repBlock I h hi u ∉ ({r} : Finset _)
  have hn : S ≠ univ := by
    obtain ⟨u,hu⟩ := hs r
    intro he
    have hm : u ∈ S := he.symm ▸ mem_univ u
    exact (mem_filter.mp hm).2 (mem_singleton.mpr hu)
  have hp := Fintype.card_pos_iff.mpr (show Nonempty (network I h).Block from ⟨r⟩)
  rw [blockPotential_spec I _ h hi, Network.remainingCost,
    decodeBlocks_one I h hi.2.1,card_singleton]
  exact MAP.Revised.initial_potential fc hn hsize hp

end Blocks

section Time

attribute [local fun_prop] ComputableInPolyTime.range_binary'

@[fun_prop] theorem inactiveCount_polytime :
    ComputableInPolyTime (fun x : Cslib.Complexity.Graph × List ℕ => inactiveCount x.1 x.2)
      (encProd encGraph encNames) encUnary := by
  unfold inactiveCount
  fun_prop

@[fun_prop] theorem activePositions_polytime :
    ComputableInPolyTime (fun x : List ℕ × List ℕ => activePositions x.1 x.2)
      (encProd encNames encNames) encNames := by
  unfold activePositions
  apply ComputableInPolyTime.filterWithInput (encA := encNat) <;> fun_prop

@[fun_prop] theorem inactivePositions_polytime :
    ComputableInPolyTime (fun x : List ℕ × List ℕ => inactivePositions x.1 x.2)
      (encProd encNames encNames) encNames := by
  unfold inactivePositions
  apply ComputableInPolyTime.filterWithInput (encA := encNat) <;> fun_prop

abbrev encPotentialInput := encProd (encProd encGraph encNames) encNames

@[fun_prop] theorem earPotential_polytime :
    ComputableInPolyTime (fun x : (Cslib.Complexity.Graph × List ℕ) × List ℕ =>
      earPotential x.1.1 x.1.2 x.2) encPotentialInput encUnary := by
  have hp := ComputableInPolyTime.fst (encProd encGraph encNames) encNames
  have ha := ComputableInPolyTime.snd (encProd encGraph encNames) encNames
  have hn := inactiveCount_polytime.comp (hp.fst'.prod ha)
  have hy := hp.snd'.prod ha
  have hi := (ComputableInPolyTime.length encNat (encL := encNames)).comp
    (inactivePositions_polytime.comp hy)
  have hm := sizeAfter_polytime.comp
    ((twinGraph_polytime.comp hp).prod (activePositions_polytime.comp hy))
  exact (hn.unary_add' hi).unary_sub' hm

abbrev encPaymentInput := encProd (encProd encPotentialInput encNames) encUnary

@[fun_prop] theorem paymentTest_polytime :
    ComputableInPolyTime
      (fun x : (((Cslib.Complexity.Graph × List ℕ) × List ℕ) × List ℕ) × ℕ =>
        paymentTest x.1.1.1.1 x.1.1.1.2 x.1.1.2 x.1.2 x.2)
      encPaymentInput encBool := by
  have hp := ComputableInPolyTime.fst (encProd encPotentialInput encNames) encUnary
  have ht := ComputableInPolyTime.snd (encProd encPotentialInput encNames) encUnary
  have ho := earPotential_polytime.comp hp.fst'
  have hn := earPotential_polytime.comp (hp.fst'.fst'.prod hp.snd')
  exact ComputableInPolyTime.decide_eq'
    ((hn.unary_add' (ht.unary_add' (.const 1))).unary_sub' ho) (.const 0)

@[fun_prop] theorem blockPotential_polytime :
    ComputableInPolyTime (fun x : Input × List ℕ => blockPotential x.1 x.2)
      (encProd encInput encNames) encUnary := by
  have hi := ComputableInPolyTime.fst encInput encNames
  have ha := ComputableInPolyTime.snd encInput encNames
  have hg := blockGraph_polytime.comp hi
  unfold blockPotential
  exact earPotential_polytime.comp
    (g := fun x : Input × List ℕ => ((blockGraph x.1,expansionNames (blockGraph x.1)),x.2))
    ((hg.prod (expansionNames_polytime.comp hg)).prod ha)

@[fun_prop] theorem blockPaymentTest_polytime :
    ComputableInPolyTime (fun x : ((Input × List ℕ) × List ℕ) × ℕ =>
      blockPaymentTest x.1.1.1 x.1.1.2 x.1.2 x.2)
      (encProd (encProd (encProd encInput encNames) encNames) encUnary) encBool := by
  have hp := ComputableInPolyTime.fst (encProd (encProd encInput encNames) encNames) encUnary
  have ht := ComputableInPolyTime.snd (encProd (encProd encInput encNames) encNames) encUnary
  have hg := blockGraph_polytime.comp hp.fst'.fst'
  unfold blockPaymentTest
  exact paymentTest_polytime.comp
    (g := fun x : ((Input × List ℕ) × List ℕ) × ℕ =>
      ((((blockGraph x.1.1.1,expansionNames (blockGraph x.1.1.1)),x.1.1.2),x.1.2),x.2))
    ((((hg.prod (expansionNames_polytime.comp hg)).prod hp.fst'.snd').prod hp.snd').prod ht)

end Time

end MAP.Backend
