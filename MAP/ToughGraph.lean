/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Half
public import MAP.Contraction
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The underlying graphs in Appendix A

The full graph retains the free and paid adjacencies. Every free label
contributes one unit when computing the mass of a cut.
-/

@[expose] public section
namespace MAP

open Finset Cslib.Multigraph Cslib.WeightedCut MAP.Contraction

theorem Mass.connected_of_cut {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (ends : E → Sym2 V) (w : E → ℝ) (hne : Nonempty V)
    (hcut : ∀ S, IsNonTrivialCut S → 2 ≤ ∑ e ∈ edgeCut ends S, w e) :
    (toSimpleGraph ends).Connected := by
  refine (connected_toSimpleGraph_iff _).mpr ⟨hne,fun S hS hp => ?_⟩
  have hc := hcut S ⟨hS,hp⟩
  by_contra! h
  rw [h,sum_empty] at hc
  exact (not_le_of_gt zero_lt_two) hc

namespace Network
variable {V F E : Type} (G : Network V F E)

def fullGraph : SimpleGraph V := toSimpleGraph (Half.ends G)

theorem fullGraph_adj_iff {x y : V} :
    G.fullGraph.Adj x y ↔ (∃ f, G.free f = s(x,y)) ∨ ∃ e, G.paid e = s(x,y) := by
  rw [fullGraph,toSimpleGraph_adj]
  constructor
  · rintro ⟨_,f|e,h⟩
    · exact .inl ⟨f,h⟩
    · exact .inr ⟨e,h⟩
  · rintro (⟨f,h⟩ | ⟨e,h⟩)
    · exact ⟨by simpa [h,Sym2.mk_isDiag_iff] using G.free_loopless f,.inl f,h⟩
    · exact ⟨by simpa [h,Sym2.mk_isDiag_iff] using G.paid_loopless e,.inr e,h⟩

variable [Fintype F] [Fintype E] [DecidableEq V]

instance fullGraphDecidable : DecidableRel G.fullGraph.Adj :=
  fun _ _ => decidable_of_iff _ (G.fullGraph_adj_iff.symm)

variable [Fintype V] {x : E → ℝ}

theorem full_cut_bound (hx : G.CutBounds x) (S : Finset V) (hS : IsNonTrivialCut S) :
    2 ≤ ∑ e ∈ edgeCut (Half.ends G) S, Sum.elim (fun _ => (1 : ℝ)) x e := by
  rw [Half.cut_ends,sum_disjSum]
  simpa only [Sum.elim_inl,Sum.elim_inr,sum_const,nsmul_eq_mul,mul_one] using hx S hS

theorem fullGraph_connected (hn : 2 ≤ Fintype.card V) (hx : G.LPFeasible x) :
    G.fullGraph.Connected :=
  Mass.connected_of_cut _ _ (Fintype.card_pos_iff.mp (by omega)) (G.full_cut_bound hx.2)

theorem blockGraph_connected_of_lp [DecidableEq F] (hm : G.FreeMatching)
    (hn : 2 ≤ Fintype.card V) (hx : G.LPFeasible x) : (G.blockGraph hm).Connected :=
  Mass.connected_of_cut _ _
    ((G.fullGraph_connected hn hx).nonempty.map (G.blockOf hm)) (fun _ => G.block_cut_bound hm hx.2)

end Network
end MAP
