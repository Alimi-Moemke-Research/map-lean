/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.SegmentRank
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Counting fractional terminal links in a free forest

The discarded labels can themselves be chosen strictly fractional.
The estimate depends on the number of free components and the branching
excess, independently of the lengths of the free paths.
-/

@[expose] public section
namespace MAP.Segment

open Finset MAP.Forest MAP.TightRows MAP.BasicPoint MAP.ForestScales

variable {V F E : Type} [Fintype V] [DecidableEq V] [Fintype F] [Fintype E]
    [DecidableEq E] (G : Network V F E) (x : E → ℝ) (r : V)

theorem count_fractional (hf : IsForest G) (hx : G.LPFeasible x)
    (hb : HasBasis G x 2 r (fractional x)) :
    ∃ R ⊆ terminalLinks G ∩ fractional x, (∑ e ∈ R, x e) ≤ internalMass G x / 2 ∧
      (columns x (terminalLinks G) R).card ≤ 3 * (parts G).card + 2 * branching G := by
  obtain ⟨p,hp⟩ := anchors hf r
  obtain ⟨L,hL,hl,hi,hc⟩ := hb
  let D := discarded G p (both G L)
  let R := D ∩ fractional x
  have hd : D ⊆ terminalLinks G := discarded_subset
  have hr : R ⊆ D := inter_subset_left
  refine ⟨R,inter_subset_inter hd Subset.rfl,?_,?_⟩
  · exact (sum_le_sum_of_subset_of_nonneg hr (f := x) (fun e _ _ => (hx.1 e).1)).trans
      (discarded_mass (both_shores hL hl) hp hx)
  · apply rank_bound hf hp hx hl hL hi hc
    · exact fun _ he => mem_fractional.mpr (mem_filter.mp he).2
    · intro e he
      obtain ⟨hs,he'⟩ := mem_filter.mp he
      obtain ⟨hm,hn⟩ := mem_sdiff.mp hs
      exact mem_sdiff.mpr ⟨hm,fun h => hn (mem_inter.mpr ⟨h,mem_fractional.mpr he'⟩)⟩

/-- The counting estimate in the form used by the two-scale argument. -/
theorem count (hf : IsForest G) (hx : G.LPFeasible x)
    (hb : HasBasis G x 2 r (fractional x)) :
    ∃ R ⊆ terminalLinks G, (∑ e ∈ R, x e) ≤ internalMass G x / 2 ∧
      ((columns x (terminalLinks G) R).card : ℝ) ≤
        3 * (parts G).card + 2 * branching G := by
  obtain ⟨R,hr,hm,hc⟩ := count_fractional G x r hf hx hb
  exact ⟨R,hr.trans inter_subset_left,hm,by exact_mod_cast hc⟩

end MAP.Segment
