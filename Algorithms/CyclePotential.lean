/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Solver
public import MAP.FirstPayment
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-!
# Appendix A. The potential after the first cycle

Both copies of the root are active. Thus a matching query on the
original block graph suffices for every subsequent payment test.
-/

@[expose] public section
namespace MAP.Backend

open Finset MAP.Matching
open Cslib.Combinatorics.HamiltonianAndGallai
open Cslib.Complexity Turing.MultiTapeTM

variable (I : Input) (A : List ℕ)

def cyclePotential : ℕ :=
  let n := inactiveCount (blockGraph I) A
  n + n - sizeAfter (blockGraph I) A

def cyclePayment (P : List ℕ) : Bool :=
  decide (cyclePotential I (A ++ visitedKeys P) + ((visitedKeys P).length + 1) -
    cyclePotential I A = 0)

@[fun_prop] theorem cyclePotential_polytime :
    ComputableInPolyTime (fun x : Input × List ℕ => cyclePotential x.1 x.2)
      (encProd encInput encNames) encUnary := by
  have p := ComputableInPolyTime.fst encInput encNames
  have g := (blockGraph_polytime.comp p).prod (ComputableInPolyTime.snd encInput encNames)
  have n := inactiveCount_polytime.comp g
  exact (n.unary_add' n).unary_sub' (sizeAfter_polytime.comp g)

@[fun_prop] theorem cyclePayment_polytime :
    ComputableInPolyTime (fun x : (Input × List ℕ) × List ℕ =>
      cyclePayment x.1.1 x.1.2 x.2)
      (encProd (encProd encInput encNames) encNames) encBool := by
  have p := ComputableInPolyTime.fst (encProd encInput encNames) encNames
  have v := visitedKeys_polytime.comp (ComputableInPolyTime.snd (encProd encInput encNames) encNames)
  have t := (ComputableInPolyTime.length encNat (encL := encNames)).comp v
  have app : ComputableInPolyTime (fun x : (Input × List ℕ) × List ℕ => x.1.2 ++ visitedKeys x.2)
      (encProd (encProd encInput encNames) encNames) encNames := by fun_prop
  have hn := cyclePotential_polytime.comp (p.fst'.prod app)
  exact ComputableInPolyTime.decide_eq'
    ((hn.unary_add' (t.unary_add' (.const 1))).unary_sub' (cyclePotential_polytime.comp p)) (.const 0)

variable (h : Valid I) (hm : (network I h).FreeMatching) (r : (network I h).Block)

set_option synthInstance.maxSize 1024

abbrev doubleCost (A : Finset (network I h).Block) :=
  Network.remainingCost (Twins.graph ((network I h).blockGraph hm) r 1) (Twins.project r 1) A

theorem cyclePotential_spec (hr : r ∈ decodeBlocks I A h) :
    cyclePotential I A = doubleCost I h hm r (decodeBlocks I A h) := by
  let G := blockGraph I
  let H := Twins.graph ((network I h).blockGraph hm) r 1
  let S := univ \ decodeNames G A
  let U := univ \ decodeBlocks I A h
  let f := (blockEquiv I h hm).toEmbedding.trans (Twins.orig 1)
  have he : S.map f = U.map (Twins.orig 1) := by
    rw [show f = (blockEquiv I h hm).toEmbedding.trans (Twins.orig 1) from rfl,← map_map]
    congr 1
    ext b
    rw [mem_map_equiv]
    simp [S,U,G,mem_decodeBlocks]
  have ha (u v : {i // i ∈ G.vertices}) : G.induced.Adj u v ↔ H.Adj (f u) (f v) :=
    (blockEquiv_adj I h hm u v).trans (Twins.orig_adj _ _ _ _ _)
  have hd : sizeAfter G A = maxMatchingSize (H.induce (U.map (Twins.orig 1) : Set _)) := by
    rw [sizeAfter_eq_induce G A S (by intro u; simp [S])]
    obtain ⟨M,hM⟩ := exists_isMaxEdgeMatching (G.induced.induce (S : Set {v // v ∈ G.vertices}))
    have top := (maxOn_map_iff (G := H) (H := G.induced.induce (S : Set {v // v ∈ G.vertices}))
      ((MAP.Matching.incl S).trans f) (fun u v => ha u.val v.val)).mpr hM
    rw [← map_map,map_incl_univ,he] at top
    rw [← top.card_induce,card_map,hM.2]
  dsimp only [cyclePotential,doubleCost,Network.remainingCost]
  rw [Twins.inactive_after_root hr 1,potential,card_map,
    card_sdiff_of_subset (subset_univ _),card_univ,inactiveCount_blocks I A h hm,hd]

end MAP.Backend
