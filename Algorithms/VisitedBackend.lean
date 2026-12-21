/- SPDX-License-Identifier: Apache-2.0 -/
module

public import TraceBackend
public import PotentialBackend
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Recovering the visited blocks of an alternating path

Each visited block contributes two consecutive endpoint names, in
either order. Exactly one name is odd. Keeping it and shifting it right
by one bit recovers the block key and preserves the order of the visits.
-/

@[expose] public section
namespace MAP.Backend

open Finset MAP.Backend.Separator MAP.Endpoint
open Cslib.Complexity Turing.MultiTapeTM

/-- Input names are endpoint names, as returned by the contact path algorithm. -/
def visitedKeys (P : List ℕ) : List ℕ :=
  (P.filter fun i => i.testBit 0).map fun i => i >>> 1

private theorem sideName_parity (b : ℕ) (t : Bool) :
    (sideName b t).testBit 0 = !t := by
  cases t <;> simp [sideName] <;> omega

theorem visitedKeys_pair (b : ℕ) (t : Bool) (P : List ℕ) :
    visitedKeys (sideName b t :: sideName b (!t) :: P) = b :: visitedKeys P := by
  have he : sideName b false >>> 1 = b := by
    rw [Nat.shiftRight_eq_div_pow,sideName]
    simp only [Bool.false_eq_true,ite_false]
    omega
  cases t <;>
    simp only [visitedKeys,List.filter_cons,sideName_parity,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,ite_false,ite_true,List.map_cons,he]

@[fun_prop] theorem visitedKeys_polytime :
    ComputableInPolyTime visitedKeys encNames encNames := by
  have hp : ComputableInPolyTime (fun i : ℕ => i.testBit 0) encNat encBool :=
    ComputableInPolyTime.binary_testBit ComputableInPolyTime.id' (.const 0)
  have hs : ComputableInPolyTime (fun i : ℕ => i >>> 1) encNat encNat :=
    ComputableInPolyTime.binary_shiftRight' ComputableInPolyTime.id' (.const 1)
  exact (ComputableInPolyTime.map hs).comp (ComputableInPolyTime.filter hp)

section Decoding

variable (I : Input) (A : List ℕ) (h : Valid I) (hm : (network I h).FreeMatching)
    (L : List (Inactive (network I h) (decodeBlocks I A h) × Bool))
    {P : List ℕ}
    (hp : P = (pairPath (network I h) (decodeBlocks I A h) L).map (pointName I A h))

include hp

theorem visitedKeys_spec :
    visitedKeys P = L.map fun x => (representative I h x.1.val).val := by
  subst P
  induction L with
  | nil => rfl
  | cons x L ih =>
    obtain ⟨b,t⟩ := x
    simp only [pairPath,List.map_cons,pointName,visitedKeys_pair,ih]

theorem visitedKeys_length : (visitedKeys P).length = L.length := by
  rw [visitedKeys_spec I A h L hp,List.length_map]

theorem visitedKeys_path_length : P.length = 2 * (visitedKeys P).length := by
  rw [visitedKeys_length I A h L hp,hp,List.length_map]
  clear hp
  induction L with
  | nil => rfl
  | cons x L ih => rw [pairPath,List.length_cons,List.length_cons,List.length_cons,ih]; omega

theorem visitedKeys_ne_nil (hne : L ≠ []) : visitedKeys P ≠ [] := by
  rw [visitedKeys_spec I A h L hp]
  exact fun h => hne (List.map_eq_nil_iff.mp h)

include hm

theorem visitedKeys_nodup (hn : (L.map Prod.fst).Nodup) : (visitedKeys P).Nodup := by
  rw [visitedKeys_spec I A h L hp]
  simpa only [List.map_map,Function.comp_def] using
    (hn.map Subtype.val_injective).map (representative_injective I h hm)

/-- Decoding the recovered keys gives exactly the blocks in the path. -/
theorem decode_visitedKeys :
    decodeBlocks I (visitedKeys P) h = (L.map fun x => x.1.val).toFinset := by
  rw [visitedKeys_spec I A h L hp]
  ext b
  simp only [mem_decodeBlocks,List.mem_toFinset,List.mem_map,
    (representative_injective I h hm).eq_iff]

theorem decode_append_visitedKeys :
    decodeBlocks I (A ++ visitedKeys P) h =
      decodeBlocks I A h ∪ (L.map fun x => x.1.val).toFinset := by
  rw [decodeBlocks_append_names,decode_visitedKeys I A h hm L hp]

theorem visitedKeys_card (hn : (L.map Prod.fst).Nodup) :
    (decodeBlocks I (visitedKeys P) h).card = (visitedKeys P).length := by
  have hd : (L.map fun x => x.1.val).Nodup := by
    simpa only [List.map_map,Function.comp_def] using hn.map Subtype.val_injective
  rw [decode_visitedKeys I A h hm L hp,List.toFinset_card_of_nodup hd,
    List.length_map,visitedKeys_length I A h L hp]

theorem visitedKeys_disjoint :
    Disjoint (decodeBlocks I A h) (decodeBlocks I (visitedKeys P) h) := by
  rw [decode_visitedKeys I A h hm L hp]
  apply disjoint_left.mpr
  intro b hb hv
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  exact x.1.property hb

theorem visitedKeys_growth (hn : (L.map Prod.fst).Nodup) :
    (decodeBlocks I (A ++ visitedKeys P) h).card =
      (decodeBlocks I A h).card + L.length := by
  rw [decodeBlocks_append_names,card_union_of_disjoint (visitedKeys_disjoint I A h hm L hp),
    visitedKeys_card I A h hm L hp hn,visitedKeys_length I A h L hp]

theorem visitedKeys_subset : visitedKeys P ⊆ (blockGraph I).vertices := by
  intro i hi
  rw [visitedKeys_spec I A h L hp] at hi
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hi
  exact (mem_blockGraph_vertices I h hm _).mpr ⟨x.1.val,rfl⟩

end Decoding

/-- Test payment using only the computed path and the active set.
The step counts visited blocks, one per pair of endpoints. -/
def visitedPayment (I : Input) (A P : List ℕ) : Bool :=
  blockPaymentTest I A (A ++ visitedKeys P) (visitedKeys P).length

@[fun_prop] theorem visitedPayment_polytime :
    ComputableInPolyTime (fun x : (Input × List ℕ) × List ℕ => visitedPayment x.1.1 x.1.2 x.2)
      (encProd (encProd encInput encNames) encNames) encBool := by
  unfold visitedPayment
  refine blockPaymentTest_polytime.comp
    (g := fun x : (Input × List ℕ) × List ℕ =>
      ((x.1,x.1.2 ++ visitedKeys x.2),(visitedKeys x.2).length)) ?_
  fun_prop

section Payment

variable (I : Input) (A : List ℕ) (h : Valid I) (hi : (network I h).IsInstance)
    (L : List (Inactive (network I h) (decodeBlocks I A h) × Bool))
    {P : List ℕ}
    (hp : P = (pairPath (network I h) (decodeBlocks I A h) L).map (pointName I A h))

include hp

theorem visitedKeys_payment :
    blockPaymentTest I A (A ++ visitedKeys P) (visitedKeys P).length = true ↔
      Network.remainingCost (expansionGraph (blockGraph I)).induced (repBlock I h hi)
        (decodeBlocks I A h ∪ decodeBlocks I (visitedKeys P) h) + (L.length + 1) ≤
      Network.remainingCost (expansionGraph (blockGraph I)).induced
        (repBlock I h hi) (decodeBlocks I A h) := by
  rw [blockPaymentTest_append I A h hi,visitedKeys_length I A h L hp]

theorem visitedPayment_spec :
    visitedPayment I A P = true ↔
      Network.remainingCost (expansionGraph (blockGraph I)).induced (repBlock I h hi)
        (decodeBlocks I A h ∪ decodeBlocks I (visitedKeys P) h) + (L.length + 1) ≤
      Network.remainingCost (expansionGraph (blockGraph I)).induced
        (repBlock I h hi) (decodeBlocks I A h) :=
  visitedKeys_payment I A h hi L hp

theorem visitedPayment_ear :
    visitedPayment I A P = true ↔
      Network.remainingCost (expansionGraph (blockGraph I)).induced (repBlock I h hi)
        (decodeBlocks I A h ∪ (L.map fun x => x.1.val).toFinset) + (L.length + 1) ≤
      Network.remainingCost (expansionGraph (blockGraph I)).induced
        (repBlock I h hi) (decodeBlocks I A h) := by
  rw [visitedPayment_spec I A h hi L hp,decode_visitedKeys I A h hi.2.1 L hp]

end Payment

/-- Consequences of an accepted contact pair for the actual computed path. -/
theorem visitedKeys_contactPath (I : Input) (A S : List ℕ) (h : Valid I)
    (hm : (network I h).FreeMatching) (e f : Entry I.2.2)
    (ht : pairTest I A S e.val.1 f.val.1 = true) :
    let P := contactPath I A S e.val.1 f.val.1
    let V := visitedKeys P
    V ≠ [] ∧ V.Nodup ∧ V ⊆ (blockGraph I).vertices ∧ P.length = 2 * V.length ∧
      Disjoint (decodeBlocks I A h) (decodeBlocks I V h) ∧
      (decodeBlocks I V h).card = V.length ∧
      (decodeBlocks I (A ++ V) h).card = (decodeBlocks I A h).card + V.length := by
  obtain ⟨L,_,hp,hne,hn,_⟩ := contactPath_realized I A S h hm e f ht
  exact ⟨visitedKeys_ne_nil I A h L hp hne,visitedKeys_nodup I A h hm L hp hn,
    visitedKeys_subset I A h hm L hp,visitedKeys_path_length I A h L hp,
    visitedKeys_disjoint I A h hm L hp,visitedKeys_card I A h hm L hp hn,
    (visitedKeys_growth I A h hm L hp hn).trans
      (congrArg (_ + ·) (visitedKeys_length I A h L hp).symm)⟩

@[fun_prop] theorem visitedKeys_contactPath_polytime :
    ComputableInPolyTime (fun x : SplitInput =>
      visitedKeys (contactPath x.1.1.1 x.1.1.2 x.1.2 x.2.1 x.2.2))
      encSplitInput encNames :=
  visitedKeys_polytime.comp contactPath_polytime

@[fun_prop] theorem visitedPayment_contactPath_polytime :
    ComputableInPolyTime (fun x : SplitInput =>
      visitedPayment x.1.1.1 x.1.1.2 (contactPath x.1.1.1 x.1.1.2 x.1.2 x.2.1 x.2.2))
      encSplitInput encBool := by
  have hp := ComputableInPolyTime.fst encEndpointInput (encProd encNat encNat)
  exact visitedPayment_polytime.comp (g := fun x : SplitInput =>
      (x.1.1,contactPath x.1.1.1 x.1.1.2 x.1.2 x.2.1 x.2.2))
    (hp.fst'.prod contactPath_polytime)

end MAP.Backend
