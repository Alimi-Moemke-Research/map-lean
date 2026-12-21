/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Spec

/-!
# Feasibility and connectivity after one label deletion

Deletion removes one label before passing to the underlying simple graph.
Other labels with the same endpoints still supply that adjacency. The
condition includes connectivity of the original graph even when the
universal quantifier over deletions is vacuous.
-/

@[expose] public section
namespace MAP

open Finset Cslib.Multigraph Cslib.WeightedCut

namespace Bridgeless

variable {V I : Type} (ends : I → Sym2 V)

def eraseLabel (i : I) : SimpleGraph V :=
  toSimpleGraph (fun j : {j // j ≠ i} => ends j.val)

theorem eraseLabel_adj {i : I} {u v : V} :
    (eraseLabel ends i).Adj u v ↔ u ≠ v ∧ ∃ j ≠ i, ends j = s(u,v) := by
  rw [eraseLabel,toSimpleGraph_adj]
  exact and_congr_right fun _ =>
    ⟨fun ⟨j,h⟩ => ⟨j.val,j.property,h⟩,fun ⟨j,hj,h⟩ => ⟨⟨j,hj⟩,h⟩⟩

variable [Fintype V] [DecidableEq V] [Fintype I]

theorem eraseLabel_connected_iff (i : I) :
    (eraseLabel ends i).Connected ↔
      Nonempty V ∧ ∀ S, IsNonTrivialCut S → ∃ j ∈ edgeCut ends S, j ≠ i := by
  classical
  rw [eraseLabel,connected_toSimpleGraph_iff]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro h S hS
    obtain ⟨j,hj⟩ := h S hS.1 hS.2
    have hh := mem_edgeCut.mp hj
    exact ⟨j.val,mem_edgeCut.mpr hh,j.property⟩
  · intro h S hS hp
    obtain ⟨j,hj,hne⟩ := h S ⟨hS,hp⟩
    exact ⟨⟨j,hne⟩,mem_edgeCut.mpr (mem_edgeCut.mp hj)⟩

/-- Two distinct labels on every cut are necessary and sufficient for
connectivity under deletion of at most one label. -/
theorem two_cut_iff (hne : Nonempty V) :
    (∀ S, IsNonTrivialCut S → 2 ≤ (edgeCut ends S).card) ↔
    (toSimpleGraph ends).Connected ∧ ∀ i, (eraseLabel ends i).Connected := by
  constructor
  · intro h
    refine ⟨(connected_toSimpleGraph_iff ends).mpr ⟨hne,fun S hS hp =>
      card_pos.mp ((by decide : 0 < 2).trans_le (h S ⟨hS,hp⟩))⟩,fun i =>
      (eraseLabel_connected_iff ends i).mpr ⟨hne,fun S hS => ?_⟩⟩
    obtain ⟨a,b,ha,hb,hab⟩ := one_lt_card_iff.mp (h S hS)
    by_cases h : a = i
    · exact ⟨b,hb,h ▸ hab.symm⟩
    · exact ⟨a,ha,h⟩
  · rintro ⟨hc,hd⟩ S hS
    obtain ⟨a,ha⟩ := ((connected_toSimpleGraph_iff ends).mp hc).2 S hS.1 hS.2
    obtain ⟨b,hb,hba⟩ := ((eraseLabel_connected_iff ends a).mp (hd a)).2 S hS
    exact one_lt_card_iff.mpr ⟨b,a,hb,ha,hba⟩

end Bridgeless

namespace Network

variable {V F E : Type} (G : Network V F E) (P : Finset E)

/-- The selected labels distinguish free edges from paid purchases. -/
def solutionEnds : F ⊕ ↥P → Sym2 V := Sum.elim G.free (fun e => G.paid e.val)

def solutionGraph : SimpleGraph V := toSimpleGraph (G.solutionEnds P)

def withoutFree (f : F) : SimpleGraph V :=
  Bridgeless.eraseLabel (G.solutionEnds P) (.inl f)

def withoutBought (e : ↥P) : SimpleGraph V :=
  Bridgeless.eraseLabel (G.solutionEnds P) (.inr e)

variable [Fintype V] [DecidableEq V] [Fintype F] [Fintype E] [DecidableEq E]

theorem solutionEnds_cut (S : Finset V) :
    (edgeCut (G.solutionEnds P) S).card =
      (edgeCut G.free S).card + (edgeCut G.paid S ∩ P).card := by
  let T := edgeCut (fun e : ↥P => G.paid e.val) S
  have he : edgeCut (G.solutionEnds P) S = (edgeCut G.free S).disjSum T := by
    ext i
    cases i with
    | inl f => rw [inl_mem_disjSum,mem_edgeCut,mem_edgeCut]; rfl
    | inr e => rw [inr_mem_disjSum,mem_edgeCut,mem_edgeCut]; rfl
  let inc : ↥P ↪ E := ⟨Subtype.val,Subtype.val_injective⟩
  have hp : T.map inc = edgeCut G.paid S ∩ P := by
    ext e
    constructor
    · intro he
      obtain ⟨a,ha,rfl⟩ := mem_map.mp he
      have hh := mem_edgeCut.mp ha
      exact mem_inter.mpr ⟨mem_edgeCut.mpr hh,a.property⟩
    · intro he
      obtain ⟨ha,hp⟩ := mem_inter.mp he
      exact mem_map.mpr ⟨⟨e,hp⟩,mem_edgeCut.mpr (mem_edgeCut.mp ha),rfl⟩
  rw [he,card_disjSum,← hp,card_map]

/-- The deletion characterization with the two sorts of labels explicit. -/
theorem feasible_iff_connected (hn : 2 ≤ Fintype.card V) :
    G.Feasible P ↔ (G.solutionGraph P).Connected ∧
      (∀ f, (G.withoutFree P f).Connected) ∧ ∀ e, (G.withoutBought P e).Connected := by
  have hv := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  have he := Bridgeless.two_cut_iff (G.solutionEnds P) hv
  simp only [solutionEnds_cut] at he
  refine he.trans (and_congr_right (fun _ => ?_))
  constructor
  · exact fun h => ⟨fun f => h (.inl f),fun e => h (.inr e)⟩
  · rintro ⟨hf,he⟩ (f|e)
    · exact hf f
    · exact he e

end Network
end MAP
