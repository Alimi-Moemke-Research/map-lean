/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.ForestSuppressed
public import MAP.ForestEars
import Mathlib.Tactic.Linarith

/-!
# Forest augmentation strictly below the half-unit threshold

If any feasible vector has value less than the number of free components
plus one half, a solution meets the strict three-halves bound. The vector
is used only to certify the hypotheses on the compressed graph. These
are existence results and do not assert a running time.
-/

@[expose] public section
namespace MAP.Forest

open Finset

variable {V F E W F' E' : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq E] {G : Network V F E}

/-- The two component bounds on a terminal compression suffice for the
strict estimate, with no fractional vector required in this step. -/
theorem Compression.strict [Fintype W] [Fintype F'] [Fintype E']
    [DecidableEq W] [DecidableEq F'] [DecidableEq E']
    {H : Network W F' E'} {π : W ↪ V} {ι : E' ↪ E}
    (h : Compression G H π ι) (hf : PathForest G) (hH : H.IsInstance)
    {J : SimpleGraph W} (hj : J ≤ H.fullGraph) (ht : Scattering J)
    (htQ : Matching.Tough (H.blockGraph hH.2.1)) :
    ∃ P : Finset E, G.Feasible P ∧ 2 * P.card + 1 ≤ 3 * (parts G).card := by
  obtain ⟨q,hq⟩ := h.retraction hf
  obtain ⟨P,hP,hcost⟩ := H.strict_of_scattering hH hj ht htQ
  refine ⟨P.map ι,h.lift hf hP,?_⟩
  rwa [card_map, ← h.blocks_card hq hH.2.1]

/-- The structural bound in Theorem E.1 for any feasible fractional vector. -/
theorem IsForest.strict_below_half (h : IsForest G) (n : 2 ≤ Fintype.card V)
    {x : E → ℝ} (hx : G.LPFeasible x) (ht : ∑ e, x e < ((parts G).card : ℝ) + 1/2) :
    ∃ P : Finset E, G.Feasible P ∧ 2 * P.card + 1 ≤ 3 * (parts G).card := by
  classical
  have hc : (Fintype.card F : ℝ) + (parts G).card = Fintype.card V := by
    exact_mod_cast h.count
  have ht' : ∑ e, x e < (Fintype.card V : ℝ) - Fintype.card F + 1/2 := by
    linarith only [ht,hc]
  have hf := h.pathForest_below_half n hx ht'
  obtain ⟨W,F',E',_,_,_,H,π,ι,hcpr⟩ := compression_exists G
  have hH := hcpr.instance_below_half hf n hx ht'
  obtain ⟨q,hq⟩ := hcpr.retraction hf
  obtain ⟨⟨J,hj,hs⟩,htQ⟩ := hcpr.tough_below_half hq hH.2.1 hf n hx ht'
  exact hcpr.strict hf hH hj hs htQ

/-- Natural-number division gives the floor in the stated cost bound. -/
theorem IsForest.floor_below_half (h : IsForest G) (n : 2 ≤ Fintype.card V)
    {x : E → ℝ} (hx : G.LPFeasible x) (ht : ∑ e, x e < ((parts G).card : ℝ) + 1/2) :
    ∃ P : Finset E, G.Feasible P ∧ P.card ≤ (3 * (parts G).card - 1) / 2 := by
  obtain ⟨P,hP,hc⟩ := h.strict_below_half n hx ht
  exact ⟨P,hP,by omega⟩

end MAP.Forest
