/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Expansion
public import BlockBackend
import Mathlib.Tactic.Linarith

/-!
# The computed expansion on MAP instances

The number of copies is bounded by the mass of any feasible weighting
of the original labelled graph, including parallel paid labels. This also
covers a single block, for which the expansion adds no copies.
-/

@[expose] public section
namespace MAP.Backend

open Finset MAP.Twins Cslib.Combinatorics.HamiltonianAndGallai
open Cslib.Complexity Turing.MultiTapeTM

variable (I : Input) (h : Valid I) (hi : (network I h).IsInstance)

include hi in
theorem encoded_block_connected : (blockGraph I).induced.Connected :=
  (blockIso I h hi.2.1).connected_iff.mpr ((network I h).blockGraph_connected hi.2.1 hi)

abbrev Rep := {j // j ∈ (expansionGraph (blockGraph I)).vertices}

def repBlock : Rep I → (network I h).Block :=
  blockEquiv I h hi.2.1 ∘ expansionMap (blockGraph I) (encoded_block_connected I h hi)

@[simp] theorem repBlock_name (u : Rep I) :
    (representative I h (repBlock I h hi u)).val = nameAt (expansionNames (blockGraph I)) u.val :=
  representative_blockEquiv I h hi.2.1 _

theorem computed_block_expansion :
    IsFactorCritical (expansionGraph (blockGraph I)).induced ∧
    Function.Surjective (repBlock I h hi) ∧
    (∀ a b, (expansionGraph (blockGraph I)).induced.Adj a b ↔ a ≠ b ∧
      (repBlock I h hi a = repBlock I h hi b ∨
        ((network I h).blockGraph hi.2.1).Adj (repBlock I h hi a) (repBlock I h hi b))) ∧
    Fintype.card (Rep I) = Fintype.card (network I h).Block + descentCost (blockGraph I) ∧
    Fintype.card (Rep I) + 1 ≤ 2 * Fintype.card (network I h).Block ∧
    ∀ x : Entry I.2.2 → ℝ, (∀ e, 0 ≤ x e) → (network I h).CutBounds x →
      (descentCost (blockGraph I) : ℝ) ≤ (∑ e, x e) - Fintype.card (network I h).Block + 1 := by
  obtain ⟨hc,hs,hadj,hn,hb⟩ :=
    expansionGraph_spec (blockGraph I) (encoded_block_connected I h hi)
  have bd := budget_of_iso (blockIso I h hi.2.1).symm hb
  rw [Fintype.card_congr (blockEquiv I h hi.2.1)] at hn
  refine ⟨hc,(blockEquiv I h hi.2.1).surjective.comp hs,?_,hn,?_,?_⟩
  · intro a b
    rw [hadj]
    exact and_congr_right (fun _ => or_congr
      (blockEquiv I h hi.2.1).injective.eq_iff.symm (blockEquiv_adj I h hi.2.1 _ _))
  · have := bd.1
    rw [show Fintype.card (Rep I) = _ from hn]
    omega
  · intro x hx hcut
    obtain ⟨w,hw,hcost,hc'⟩ := (network I h).blockGraph_weights hi.2.1 hx hcut
    linarith only [bd.2 w hw hc',hcost]

@[fun_prop] theorem computed_block_expansion_polytime :
    ComputableInPolyTime (fun I : Input =>
      ((expansionGraph (blockGraph I),expansionNames (blockGraph I)),descentCost (blockGraph I)))
      encInput (encProd (encProd encGraph encNames) encUnary) :=
  ((expansionGraph_polytime.prod expansionNames_polytime).prod descentCost_polytime).comp
    blockGraph_polytime

end MAP.Backend
