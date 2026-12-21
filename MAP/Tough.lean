/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.ToughGraph
public import MAP.ElementaryCore
public import MAP.Mass
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Toughness below the first unit of excess

For a nonempty separator, apply the label count from Section 5 to
all components left after its deletion. If they outnumber the deleted
vertices, their disjoint sets of incident labels already carry at least
the order of the graph plus one unit of weight.
-/

@[expose] public section
namespace MAP

open Finset Cslib.Multigraph Cslib.WeightedCut MAP.Contraction
open Cslib.Combinatorics.HamiltonianAndGallai

namespace Mass

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (ends : E → Sym2 V) [DecidableRel (toSimpleGraph ends).Adj]
    (w : E → ℝ) (hloop : ∀ e, ¬ (ends e).IsDiag) (hw : ∀ e, 0 ≤ w e)
    (hcut : ∀ S, IsNonTrivialCut S → 2 ≤ ∑ e ∈ edgeCut ends S, w e)

include hloop hw hcut

theorem component_surplus_lower {S : Finset V} (hS : S.Nonempty)
    (hsize : S.card ≤ (inducedCompFinsets (toSimpleGraph ends) (univ \ S)).card) :
    (Fintype.card V : ℝ) +
      ↑((inducedCompFinsets (toSimpleGraph ends) (univ \ S)).card - S.card) ≤ ∑ e, w e := by
  let G := toSimpleGraph ends
  let C := inducedCompFinsets G (univ \ S)
  have hd : ∀ K ∈ C, Disjoint S K := by
    intro K hK
    refine disjoint_left.mpr fun v hv hvK => ?_
    exact (mem_sdiff.mp ((mem_inducedCompFinsets_props G _ hK).subset hvK)).2 hv
  have hn : ∀ K ∈ C, K.Nonempty :=
    fun _ hK => (mem_inducedCompFinsets_props G _ hK).nonempty
  have hex : ∀ K ∈ C, ∀ v ∈ K, ∀ u, G.Adj v u → u ∉ K → u ∈ S := by
    intro K hK v hv u ha h
    by_contra hu
    exact h ((mem_inducedCompFinsets_props G _ hK).closed _ hv _
      (mem_sdiff.mpr ⟨mem_univ _,hu⟩) ha)
  have hl := internal_lower ends w hloop hw hcut hS hsize
    (Gallai.pairwise_components G _) hd hn hex
  rw [Gallai.biUnion_components,union_sdiff_of_subset (subset_univ _),card_univ] at hl
  exact hl.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun e _ _ => hw e))

theorem tough_of_mass (hsmall : (∑ e, w e) < (Fintype.card V : ℝ) + 1) :
    Matching.Tough (toSimpleGraph ends) := by
  intro S hS
  by_contra! h
  have hc := component_surplus_lower ends w hloop hw hcut hS h.le
  have hpos : (1 : ℝ) ≤
      ↑((inducedCompFinsets (toSimpleGraph ends) (univ \ S)).card - S.card) := by
    exact_mod_cast Nat.sub_pos_of_lt h
  linarith

end Mass

namespace Network
variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E] [DecidableEq V]
    (G : Network V F E) {x : E → ℝ}

theorem fullGraph_tough (hx : G.LPFeasible x)
    (hsmall : (∑ e, x e) < (Fintype.card V : ℝ) - Fintype.card F + 1) :
    Matching.Tough G.fullGraph := by
  let : DecidableRel (toSimpleGraph (Half.ends G)).Adj := G.fullGraphDecidable
  apply Mass.tough_of_mass (Half.ends G) (Sum.elim (fun _ => (1 : ℝ)) x)
  · rintro (f|e)
    · exact G.free_loopless f
    · exact G.paid_loopless e
  · rintro (f|e)
    · exact zero_le_one
    · exact (hx.1 e).1
  · exact G.full_cut_bound hx.2
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,sum_const,card_univ,nsmul_eq_mul,mul_one]
    linarith

theorem blockGraph_tough [DecidableEq F] (hm : G.FreeMatching) (hx : G.LPFeasible x)
    (hsmall : (∑ e, x e) < (Fintype.card V : ℝ) - Fintype.card F + 1) :
    Matching.Tough (G.blockGraph hm) := by
  let : DecidableRel (toSimpleGraph (project G.paid (G.blockOf hm))).Adj :=
    G.blockGraphDecidable hm
  apply Mass.tough_of_mass (project G.paid (G.blockOf hm)) (fun e => x e.val)
    (fun e => e.property) (fun e => (hx.1 e.val).1) (fun _ => G.block_cut_bound hm hx.2)
  have hcard : (Fintype.card G.Block : ℝ) + Fintype.card F = Fintype.card V := by
    exact_mod_cast G.card_block_add_free hm
  exact lt_of_le_of_lt (G.block_mass_le hm fun e => (hx.1 e).1) (by linarith)

end Network
end MAP
