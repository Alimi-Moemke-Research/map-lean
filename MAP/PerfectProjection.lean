/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.PerfectSplit
import MAP.BoxRepair
import MAP.PerfectRepair
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Projection after splitting a vertex

The projected capacities need not lie in the unit box. Restore the
boxes using the real and integer repair lemmas on the original graph.
-/

@[expose] public section
namespace MAP.PerfectSplit
open Finset Cslib.Multigraph Cslib.WeightedCut

variable {V F E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype F] (G : Network V F E) (v : V)

theorem project_lp (hall : G.Feasible univ) (y : Paid G v → ℝ)
    (hy : (split G v).LPFeasible y) :
    ∃ x : E → ℝ, G.LPFeasible x ∧ (∑ e, x e) ≤ ∑ d, y d := by
  have hn : ∀ e, 0 ≤ merge G v y e := fun _ => sum_nonneg fun d _ => (hy.1 d).1
  have hc : G.CutBounds (merge G v y) := by
    intro T ht
    have hh := hy.2 _ (expand_nontrivial v ht)
    rw [free_expand] at hh
    rw [merge_cut]
    exact hh
  obtain ⟨x,hx,hb⟩ := G.box_repair hall _ hn hc
  rw [merge_sum] at hb
  exact ⟨x,hx,hb⟩

theorem project_integral (hall : G.Feasible univ) (R : Finset (Paid G v))
    (hr : (split G v).Feasible R) :
    ∃ Q : Finset E, G.Feasible Q ∧ Q.card ≤ R.card := by
  let y (d : Paid G v) : ℕ := if d ∈ R then 1 else 0
  have hc (T : Finset V) (ht : IsNonTrivialCut T) :
      2 ≤ (edgeCut G.free T).card + ∑ e ∈ edgeCut G.paid T, merge G v y e := by
    have hh := hr _ (expand_nontrivial v ht)
    rw [free_expand] at hh
    rw [merge_cut]
    simpa [y,filter_mem_eq_inter] using hh
  obtain ⟨Q,hq,hb⟩ := G.integer_repair hall _ hc
  rw [merge_sum] at hb
  exact ⟨Q,hq,by simpa [y] using hb⟩

end MAP.PerfectSplit
