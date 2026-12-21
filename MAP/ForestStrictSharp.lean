/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.ForestThreshold
public import MAP.ForestStrict
public import MAP.ForestDecomposition
import Mathlib.Tactic.NormNum

/-! # The boundary example in the notation of the strict forest theorem -/

@[expose] public section
namespace MAP.ForestThreshold

open Finset MAP.Forest

set_option maxHeartbeats 2000000 in
theorem parts_card : (parts network).card = 4 := by decide

theorem network_pathForest : PathForest network := by
  refine ⟨(isForest_iff_count network).mpr ?_,by decide⟩
  rw [parts_card]
  decide

/-- Equality in the LP hypothesis already invalidates the conclusion of
the strict theorem on a simple instance with four free paths. -/
theorem boundary_failure :
    PathForest network ∧ 2 ≤ Fintype.card Vertex ∧
    Function.Injective (Sum.elim network.free network.paid) ∧
    network.LPFeasible halfPoint ∧
    (∑ e, halfPoint e) = ((parts network).card : ℝ) + 1/2 ∧
    (∀ x, network.LPFeasible x → (∑ e, halfPoint e) ≤ ∑ e, x e) ∧
    ¬ ∃ P, network.Feasible P ∧ P.card ≤ (3 * (parts network).card - 1) / 2 := by
  refine ⟨network_pathForest,by decide,simple,halfPoint_feasible,?_,?_,?_⟩
  · rw [parts_card,halfPoint_sum]
    norm_num
  · rw [halfPoint_sum]
    exact fun _ => halfPoint_optimal
  · rintro ⟨P,hP,hc⟩
    rw [parts_card] at hc
    exact (show ¬ 6 ≤ (3 * 4 - 1) / 2 by decide) ((integralSet_optimal hP).trans hc)

end MAP.ForestThreshold
