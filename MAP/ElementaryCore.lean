/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Allowed

/-! # Toughness and the graph of allowed edges -/

@[expose] public section
namespace MAP.Matching

open Finset SimpleGraph
open Cslib.Combinatorics.HamiltonianAndGallai

variable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every deletion of a nonempty vertex set leaves at most as many
components as the number of deleted vertices. -/
def Tough : Prop :=
  ∀ S : Finset V, S.Nonempty → (inducedCompFinsets G (univ \ S)).card ≤ S.card

/-- All edges in at least one maximum matching, on the original vertices. -/
def allowedGraph : SimpleGraph V where
  Adj := Allowed G
  symm := ⟨by
    rintro a b ⟨M,hm,h⟩
    exact ⟨M,hm,by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨by
    rintro a ⟨M,hm,h⟩
    exact (show G.Adj a a from G.mem_edgeFinset.mp (hm.1.1 h)).ne rfl⟩

@[simp] theorem allowedGraph_adj {u v : V} :
    (allowedGraph G).Adj u v ↔ Allowed G u v := Iff.rfl

end MAP.Matching
