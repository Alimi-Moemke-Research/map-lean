/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.BoundedRoundCore
public import MAP.WeightedHalf
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Charging unit labels at cost

Apply weighted rounding to the normalized network with fixed cost zero.
After decoding, charge the original price for each unit label exactly once.
-/

@[expose] public section
namespace MAP.BoundedPrices

open Finset MAP.Weighted MAP.Half

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : Network V F E)

/-- It suffices to construct the prescribed marginal law for instances
without a proper three-edge split of the specified kind. -/
theorem half_of_leaf (c : E → ℝ) {B : ℕ} (hbase : LeafBound (13/16) (size G) B) :
    HalfBound G c := by
  intro y hy hh
  obtain ⟨P,hf,hcost⟩ := hbase.round (normalized_size G y) (normalized_safe G y hy hh)
    (fun i => c i.val) (le_refl 0)
  have hd : Disjoint (ones y) (P.map (incl (halves y))) := by
    refine disjoint_left.mpr fun e hu he => ?_
    obtain ⟨i,_,rfl⟩ := mem_map.mp he
    have h := (mem_halves y).mp i.property
    change i.val ∈ ones y at hu
    norm_num [(mem_ones y).mp hu] at h
  refine ⟨Weighted.decoded y P,decoded_feasible G y hf,?_⟩
  rw [Weighted.decoded,sum_union hd,sum_map,sum_subtype (halves y) (fun _ => Iff.rfl) c]
  rw [zero_add,zero_add] at hcost
  refine add_le_add le_rfl (hcost.trans_eq ?_)
  ring

end MAP.BoundedPrices
