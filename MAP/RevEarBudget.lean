/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.RevEarMinimum
public import MAP.RevLift
import Mathlib.Tactic.Linarith

/-!
# Paying for a minimum ear decomposition

The elementary lift gives a common upper bound for the minimum number
of even ears. A decomposition attaining this minimum supplies a fixed
representative graph with no copy of the prescribed root.
-/

@[expose] public section
namespace MAP.RevEar

open Finset MAP.Twins Cslib.Combinatorics.HamiltonianAndGallai

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj]

theorem minimum_budget (conn : G.Connected) (hn : 2 ≤ Fintype.card V) (r : V) :
    ∃ k, Minimum G r k ∧ Budget G k := by
  obtain ⟨n,h,hb⟩ := RevLift.expansion conn hn
  exact minimum_of_budget r h hb

/-- Each extra representative belongs to a distinct nonroot block.
The support of the copies is chosen before the weights. -/
theorem block_expansion
    {F E : Type} [Fintype F] [Fintype E] [DecidableEq F] [DecidableEq E]
    (N : Network V F E) (hN : N.IsInstance) (hm : 2 ≤ Fintype.card N.Block) (r : N.Block) :
    ∃ D : Finset N.Block, r ∉ D ∧ Minimum (N.blockGraph hN.2.1) r D.card ∧
      IsFactorCritical (onReps (N.blockGraph hN.2.1) D) ∧ D.card + 1 ≤ Fintype.card N.Block ∧
      ∀ x : E → ℝ, (∀ e, 0 ≤ x e) → N.CutBounds x →
        (D.card : ℝ) ≤ (∑ e, x e) - Fintype.card N.Block + 1 := by
  obtain ⟨k,hmin,hb⟩ := minimum_budget (N.blockGraph_connected hN.2.1 hN) hm r
  obtain ⟨D,_,hr,hd,hfc⟩ := hmin.1.critical
  subst k
  refine ⟨D,hr,hmin,hfc,hb.1,?_⟩
  intro x hx hcut
  obtain ⟨w, hw, hmass, hwcut⟩ := N.blockGraph_weights hN.2.1 hx hcut
  linarith only [hb.2 w hw hwcut,hmass]

end MAP.RevEar
