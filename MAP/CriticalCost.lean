/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.MainBound
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # The final quotient in the proof of Theorem B.1 -/

@[expose] public section
namespace MAP.Network

open Finset MAP.Matching MAP.Endpoint Cslib.Combinatorics.HamiltonianAndGallai

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq F] [DecidableEq E] (G : Network V F E)

/-- No flag is needed. The copy bound and the possible repair of the root
give a total of at most the number of blocks plus half the surviving mass. -/
theorem critical_cost (hi : G.IsInstance) (r : G.Block) (o : Orientation G)
    (hc : IsFactorCritical (graph G {r} hi.2.1 o ∅))
    {x : E → ℝ} (h0 : ∀ e, 0 ≤ x e) (hx : G.CutBounds x) :
    ∃ Q, G.Feasible Q ∧ 2 * (Q.card : ℝ) ≤ 2 * (Fintype.card G.Block : ℝ) + ∑ e, x e := by
  have hpos : 1 ≤ Fintype.card G.Block := Fintype.card_pos_iff.mpr ⟨r⟩
  by_cases hm : 2 ≤ Fintype.card G.Block
  · obtain ⟨U,fin,dec,K,rel,π,z,hK,hπ,hadj,size,_,bound⟩ := Twins.block_expansion G hi hm
    have step := G.paying_step hi.2.1 hi.2.2 o ∅ hK hπ hadj
    obtain ⟨B,hSB,hB,hstart⟩ := G.root_protection hi.2.1 r ∅
    obtain ⟨P,_,hp,hcost⟩ := buy_ears step hSB (singleton_nonempty r) hc hstart
    obtain ⟨Q,_,hq,hfeas⟩ := G.repair hi.2.2 hp
    have hs : (univ.filter fun u => π u ∉ ({r} : Finset G.Block)) ≠ univ := by
      obtain ⟨a,ha⟩ := hπ r
      intro he
      have hu : a ∈ univ.filter (fun u => π u ∉ ({r} : Finset G.Block)) := by rw [he]; exact mem_univ _
      exact (mem_filter.mp hu).2 (mem_singleton.mpr ha)
    have init := MAP.Revised.initial_potential hK hs size hpos
    simp only [remainingCost,card_singleton,card_empty,Nat.zero_add] at hcost
    refine ⟨Q,hfeas,?_⟩
    rw [card_empty] at hB
    have hq' : 2 * (Q.card : ℝ) + 1 ≤ 3 * (Fintype.card G.Block : ℝ) + z := by
      exact_mod_cast (show 2 * Q.card + 1 ≤ 3 * Fintype.card G.Block + z by omega)
    linarith only [bound x h0 hx,hq']
  · have he : Fintype.card G.Block = 1 := by omega
    obtain ⟨Q,hq,hf,_⟩ := G.one_block hi ((G.card_block hi.2.1).symm.trans he)
    refine ⟨Q,hf.1,?_⟩
    rw [he,hq]
    exact le_add_of_nonneg_right (sum_nonneg fun e _ => h0 e)

end MAP.Network
