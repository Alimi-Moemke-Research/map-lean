/- SPDX-License-Identifier: Apache-2.0 -/
module

public import EarLoop
public import VisitedBackend
public import MAP.PairCoverage
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-!
# Finding a paying pair by exhaustive search

The algorithm examines ordered pairs of original keys. It tests the split
graph, then checks the price of the actual path obtained by tracing the
chosen perfect matching. A single pair works for every possible choice
of that matching.
-/

@[expose] public section
namespace MAP.Backend

open Finset MAP.Endpoint
open Cslib.Combinatorics.HamiltonianAndGallai
open Cslib.Complexity Turing.MultiTapeTM

variable (I : Input) (A S : List ℕ)

def keyPairs (I : Input) : List (ℕ × ℕ) :=
  let keys := I.2.2.map Prod.fst
  keys.flatMap fun i => keys.map fun j => (i,j)

def acceptPair (t : ℕ × ℕ) : Bool :=
  pairTest I A S t.1 t.2 &&
    visitedPayment I A (contactPath I A S t.1 t.2)

def payingPairs : List (ℕ × ℕ) := (keyPairs I).filter (acceptPair I A S)

def choosePair : ℕ × ℕ := (payingPairs I A S).headD (0,0)

abbrev encKeyPair := encProd encNat encNat
abbrev encKeyPairs := encList encKeyPair

@[fun_prop] theorem keyPairs_polytime :
    ComputableInPolyTime keyPairs encInput encKeyPairs := by
  unfold keyPairs
  fun_prop

@[fun_prop] theorem acceptPair_polytime :
    ComputableInPolyTime (fun x : SplitInput => acceptPair x.1.1.1 x.1.1.2 x.1.2 x.2)
      encSplitInput encBool :=
  ComputableInPolyTime.bool_and' pairTest_polytime visitedPayment_contactPath_polytime

@[fun_prop] theorem payingPairs_polytime :
    ComputableInPolyTime (fun x : EndpointInput => payingPairs x.1.1 x.1.2 x.2)
      encEndpointInput encKeyPairs := by
  have hp := ComputableInPolyTime.fst (encProd encInput encNames) encNames
  exact ComputableInPolyTime.filterWithInput (keyPairs_polytime.comp hp.fst') acceptPair_polytime

@[fun_prop] theorem choosePair_polytime :
    ComputableInPolyTime (fun x : EndpointInput => choosePair x.1.1 x.1.2 x.2)
      encEndpointInput encKeyPair :=
  (ComputableInPolyTime.headD (encA := encKeyPair) (0,0)).comp payingPairs_polytime

theorem mem_keyPairs (i j : ℕ) :
    (i,j) ∈ keyPairs I ↔ i ∈ I.2.2.map Prod.fst ∧ j ∈ I.2.2.map Prod.fst := by
  simp [keyPairs]

set_option synthInstance.maxSize 512

variable (h : Valid I) (hi : (network I h).IsInstance)
    (ha : (decodeBlocks I A h).Nonempty) (hne : decodeBlocks I A h ≠ univ)
    (hc : IsFactorCritical (graph (network I h) (decodeBlocks I A h) hi.2.1
      (rowOrientation I h hi.2.1) (selection I.2.1 S)))

include ha hne hc

theorem payingPairs_nonempty : payingPairs I A S ≠ [] := by
  obtain ⟨hK,hπ,hadj,_⟩ := computed_block_expansion I h hi
  obtain ⟨e,f,hef,path,pay⟩ := (network I h).paying_pair hi.2.1 hi.2.2
    (rowOrientation I h hi.2.1) (selection I.2.1 S) hK hπ hadj _ ha hne hc
  have ht := (pairTest_iff I A S h hi.2.1 e f hef).mpr path
  obtain ⟨L,es,hp,_,hn,hr,_⟩ := contactPath_realized I A S h hi.2.1 e f ht
  have hd := pay L _ hn hr List.mem_cons_self (by simp)
  have ht' := (visitedPayment_ear I A h hi L hp).mpr hd
  refine List.ne_nil_of_mem (a := (e.val.1,f.val.1)) ?_
  exact List.mem_filter.mpr ⟨(mem_keyPairs I _ _).mpr ⟨key_mem e,key_mem f⟩,
    by rw [acceptPair,Bool.and_eq_true]; exact ⟨ht,ht'⟩⟩

theorem choosePair_spec :
    ∃ e f : Entry I.2.2, choosePair I A S = (e.val.1,f.val.1) ∧
      pairTest I A S e.val.1 f.val.1 = true ∧
      visitedPayment I A (contactPath I A S e.val.1 f.val.1) = true := by
  have hn := payingPairs_nonempty I A S h hi ha hne hc
  have hm : choosePair I A S ∈ payingPairs I A S := by
    unfold choosePair
    cases he : payingPairs I A S with
    | nil => exact False.elim (hn he)
    | cons => exact List.mem_cons_self
  generalize choosePair I A S = p at hm ⊢
  obtain ⟨i,j⟩ := p
  obtain ⟨hs,hpass⟩ := List.mem_filter.mp hm
  obtain ⟨he,hf⟩ := (mem_keyPairs I i j).mp hs
  obtain ⟨e,rfl⟩ := mem_keys_iff.mp he
  obtain ⟨f,rfl⟩ := mem_keys_iff.mp hf
  rw [acceptPair,Bool.and_eq_true] at hpass
  exact ⟨e,f,rfl,hpass⟩

end MAP.Backend
