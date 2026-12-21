/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CyclePotential
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-!
# Appendix A. Finding the next ear after the initial cycle

Each trial uses the same labelled path and matching tests as the
ordinary selector. Its payment test uses the inactive block graph.
-/

@[expose] public section
namespace MAP.Backend

open Finset MAP.Endpoint
open Cslib.Combinatorics.HamiltonianAndGallai
open Cslib.Complexity Turing.MultiTapeTM

set_option synthInstance.maxSize 1024

@[fun_prop] theorem cyclePayment_contactPath_polytime :
    ComputableInPolyTime (fun x : SplitInput =>
      cyclePayment x.1.1.1 x.1.1.2 (contactPath x.1.1.1 x.1.1.2 x.1.2 x.2.1 x.2.2))
      encSplitInput encBool := by
  have hp := ComputableInPolyTime.fst encEndpointInput (encProd encNat encNat)
  exact cyclePayment_polytime.comp (g := fun x : SplitInput =>
      (x.1.1,contactPath x.1.1.1 x.1.1.2 x.1.2 x.2.1 x.2.2))
    (hp.fst'.prod contactPath_polytime)

variable (I : Input) (A S : List ℕ)

def acceptCyclePair (t : ℕ × ℕ) : Bool :=
  pairTest I A S t.1 t.2 &&
    cyclePayment I A (contactPath I A S t.1 t.2)

def payingCyclePairs : List (ℕ × ℕ) := (keyPairs I).filter (acceptCyclePair I A S)

def chooseCyclePair : ℕ × ℕ := (payingCyclePairs I A S).headD (0,0)

@[fun_prop] theorem acceptCyclePair_polytime :
    ComputableInPolyTime (fun x : SplitInput => acceptCyclePair x.1.1.1 x.1.1.2 x.1.2 x.2)
      encSplitInput encBool :=
  ComputableInPolyTime.bool_and' pairTest_polytime cyclePayment_contactPath_polytime

@[fun_prop] theorem payingCyclePairs_polytime :
    ComputableInPolyTime (fun x : EndpointInput => payingCyclePairs x.1.1 x.1.2 x.2)
      encEndpointInput encKeyPairs := by
  have hp := ComputableInPolyTime.fst (encProd encInput encNames) encNames
  exact ComputableInPolyTime.filterWithInput (keyPairs_polytime.comp hp.fst') acceptCyclePair_polytime

@[fun_prop] theorem chooseCyclePair_polytime :
    ComputableInPolyTime (fun x : EndpointInput => chooseCyclePair x.1.1 x.1.2 x.2)
      encEndpointInput encKeyPair :=
  (ComputableInPolyTime.headD (encA := encKeyPair) (0,0)).comp payingCyclePairs_polytime

def pickCycleEar (I : Input) (A S : List ℕ) : EarState :=
  let t := chooseCyclePair I A S
  (visitedKeys (contactPath I A S t.1 t.2),earKeys I A S t.1 t.2)

theorem pickCycleEar_polytime : EarTime pickCycleEar := by
  have hp : ComputableInPolyTime (fun x : EndpointInput => x)
      encEndpointInput encEndpointInput := ComputableInPolyTime.id'
  have h := (visitedKeys_contactPath_polytime.prod earKeys_polytime).comp
    (g := fun x : EndpointInput => (x,chooseCyclePair x.1.1 x.1.2 x.2)) (hp.prod chooseCyclePair_polytime)
  exact h

variable (h : Valid I) (hi : (network I h).IsInstance)
    (ha : (decodeBlocks I A h).Nonempty) (hne : decodeBlocks I A h ≠ univ)
    (hc : IsFactorCritical (graph (network I h) (decodeBlocks I A h) hi.2.1
      (rowOrientation I h hi.2.1) (selection I.2.1 S)))

    (r : (network I h).Block) (hr : r ∈ decodeBlocks I A h)
    (hK : IsFactorCritical (Twins.graph ((network I h).blockGraph hi.2.1) r 1))

theorem cyclePayment_ear
    (L : List (Inactive (network I h) (decodeBlocks I A h) × Bool)) {P : List ℕ}
    (hp : P = (pairPath (network I h) (decodeBlocks I A h) L).map (pointName I A h))
    (hr : r ∈ decodeBlocks I A h) :
    cyclePayment I A P = true ↔
      doubleCost I h hi.2.1 r (decodeBlocks I A h ∪ (L.map fun x => x.1.val).toFinset)
        +
        (L.length + 1) ≤ doubleCost I h hi.2.1 r (decodeBlocks I A h) := by
  have hr' : r ∈ decodeBlocks I (A ++ visitedKeys P) h := by
    rw [decodeBlocks_append]
    exact mem_union_left _ hr
  rw [cyclePayment,decide_eq_true_eq,Nat.sub_eq_zero_iff_le,cyclePotential_spec I _ h hi.2.1 r hr',
    cyclePotential_spec I A h hi.2.1 r hr,decode_append_visitedKeys I A h hi.2.1 L hp,
    visitedKeys_length I A h L hp]

include ha hne hc hr hK

theorem payingCyclePairs_nonempty : payingCyclePairs I A S ≠ [] := by
  have hπ : Function.Surjective (Twins.project r 1) := fun v => ⟨Twins.orig 1 v,rfl⟩
  obtain ⟨e,f,hef,path,pay⟩ := (network I h).paying_pair hi.2.1 hi.2.2
    (rowOrientation I h hi.2.1) (selection I.2.1 S) hK hπ (fun _ _ => Iff.rfl) _ ha hne hc
  have ht := (pairTest_iff I A S h hi.2.1 e f hef).mpr path
  obtain ⟨L,es,hp,_,hn,hreal,_⟩ := contactPath_realized I A S h hi.2.1 e f ht
  have hd := pay L _ hn hreal List.mem_cons_self (by simp)
  have ht' := (cyclePayment_ear I A h hi r L hp hr).mpr hd
  refine List.ne_nil_of_mem (a := (e.val.1,f.val.1)) ?_
  exact List.mem_filter.mpr ⟨(mem_keyPairs I _ _).mpr ⟨key_mem e,key_mem f⟩,
    by rw [acceptCyclePair,Bool.and_eq_true]; exact ⟨ht,ht'⟩⟩

theorem chooseCyclePair_spec :
    ∃ e f : Entry I.2.2, chooseCyclePair I A S = (e.val.1,f.val.1) ∧
      pairTest I A S e.val.1 f.val.1 = true ∧
      cyclePayment I A (contactPath I A S e.val.1 f.val.1) = true := by
  have hn := payingCyclePairs_nonempty I A S h hi ha hne hc r hr hK
  have hm : chooseCyclePair I A S ∈ payingCyclePairs I A S := by
    unfold chooseCyclePair
    cases he : payingCyclePairs I A S with
    | nil => exact False.elim (hn he)
    | cons => exact List.mem_cons_self
  generalize chooseCyclePair I A S = p at hm ⊢
  obtain ⟨i,j⟩ := p
  obtain ⟨hs,hpass⟩ := List.mem_filter.mp hm
  obtain ⟨he,hf⟩ := (mem_keyPairs I i j).mp hs
  obtain ⟨e,rfl⟩ := mem_keys_iff.mp he
  obtain ⟨f,rfl⟩ := mem_keys_iff.mp hf
  rw [acceptCyclePair,Bool.and_eq_true] at hpass
  exact ⟨e,f,rfl,hpass⟩

theorem pickCycleEar_spec :
    ∃ (L : List (Inactive (network I h) (decodeBlocks I A h) × Bool)) (es : List (Entry I.2.2)),
      (L.map Prod.fst).Nodup ∧ Realized (network I h) (decodeBlocks I A h) hi.2.1
        (rowOrientation I h hi.2.1) (selection I.2.1 S) none L es ∧
      es.Nodup ∧ decodeBlocks I (pickCycleEar I A S).1 h = (L.map fun x => x.1.val).toFinset ∧
      selection I.2.2 (pickCycleEar I A S).2 = es.toFinset ∧
      doubleCost I h hi.2.1 r (decodeBlocks I A h ∪ decodeBlocks I (pickCycleEar I A S).1 h) + (L.length + 1) ≤ doubleCost I h hi.2.1 r (decodeBlocks I A h) := by
  dsimp only [pickCycleEar]
  obtain ⟨e,f,he,ht,hpay⟩ := chooseCyclePair_spec I A S h hi ha hne hc r hr hK
  rw [he]
  obtain ⟨L,es,hp,_,hn,hreal,hnd,hkeys⟩ := earKeys_spec I A S h hi.2.1 e f ht
  refine ⟨L,_,hn,hreal,hnd,decode_visitedKeys I A h hi.2.1 L hp,?_,
    ?_⟩
  · rw [hkeys,selection_map_keys h.2]
  · rw [decode_visitedKeys I A h hi.2.1 L hp]
    exact (cyclePayment_ear I A h hi r L hp hr).mp hpay

end MAP.Backend
