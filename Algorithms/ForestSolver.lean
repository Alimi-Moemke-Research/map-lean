/- SPDX-License-Identifier: Apache-2.0 -/
module

public import StrictSolver
public import ForestSpec
public import MAP.ForestLift
public import MAP.ForestDecomposition

/-!
# Forest augmentation at the degree lower bound

The free components determine the reduced graph, including which
paid labels to discard. The algorithm receives only the graph.
-/

@[expose] public section
namespace MAP.Backend

open Finset MAP.Forest Cslib.Complexity Turing.MultiTapeTM

set_option synthInstance.maxSize 1024

def solveForest (I : Input) : List ℕ := solveStrict (compress I)

theorem solveForest_polytime :
    ComputableInPolyTime solveForest encInput encNames :=
  solveStrict_polytime.comp compress_polytime

/-- It suffices that the LP admits a feasible vector of value equal
to the number of free components. The degree bound certifies optimality. -/
theorem forest_polytime :
    ComputableInPolyTime solveForest encInput encNames ∧
    ∀ (I : Input) (h : Valid I), 2 ≤ Fintype.card (Vtx I) →
      IsForest (network I h) →
      (∃ x : Entry I.2.2 → ℝ, (network I h).LPFeasible x ∧
        ∑ e, x e = ((parts (network I h)).card : ℝ)) →
      (solveForest I).Nodup ∧ (∀ k ∈ solveForest I, k ∈ I.2.2.map Prod.fst) ∧
      (network I h).Feasible (selection I.2.2 (solveForest I)) ∧
      (solveForest I).length ≤ (3 * (parts (network I h)).card - 1) / 2 := by
  refine ⟨solveForest_polytime,?_⟩
  rintro I h n hf ⟨x,hx,hcost⟩
  have hc : (Fintype.card (Entry I.2.1) : ℝ) + (parts (network I h)).card =
      Fintype.card (Vtx I) := by exact_mod_cast hf.count
  have hv : ∑ e, x e = (Fintype.card (Vtx I) : ℝ) - Fintype.card (Entry I.2.1) := by
    rw [hcost,← hc,add_sub_cancel_left]
  have hp := hf.pathForest n hx hv
  have hc' := compress_spec I h hp
  obtain ⟨hn,hk,ho,hb⟩ :=
    strict_polytime.2 (compress I) (compress_valid I h) (hc'.isInstance hp n hx hv)
  refine ⟨hn,fun k hmem => compressed_keys_subset I (hk k hmem),?_,?_⟩
  · have hlo := hc'.lift hp ho
    rw [compressed_selection I h _ hk] at hlo
    exact hlo
  · have hl := hb _ (hc'.lpFeasible n hx hv)
    rw [hc'.sum_weights n hx hv,hcost,Nat.floor_natCast] at hl
    exact hl

end MAP.Backend
