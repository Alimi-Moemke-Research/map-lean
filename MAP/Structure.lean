/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Matching
public import MAP.Cost
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.BondyChvatalEdmondsGallaiAndRedei.EdmondsGallai

/-! # Consequences of the matching library for the endpoint and block graphs -/

@[expose] public section
namespace MAP.Matching

open Finset SimpleGraph
open Cslib.Combinatorics.HamiltonianAndGallai
open Cslib.ForMathlib.SimpleGraph.Subgraph (IsMaximumMatching IsAugmentingPath)

variable {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- A matching leaving exactly one vertex exposed is maximum. -/
theorem near_perfect_max {M : G.Subgraph} (hM : M.IsMatching)
    (hone : M.verts.ncard + 1 = Fintype.card V) : IsMaximumMatching M := by
  refine SimpleGraph.Subgraph.isMaximumMatching_iff_ncard.mpr ⟨hM, ?_⟩
  intro N hN
  have hn : N.verts.ncard ≤ Fintype.card V := by
    simpa [Nat.card_eq_fintype_card] using Set.ncard_le_ncard (Set.subset_univ N.verts)
  rw [hN.ncard_verts_eq_two_mul] at hn
  rw [hM.ncard_verts_eq_two_mul] at hone
  omega

/-- The component count used in the flexibility proof. -/
theorem near_perfect_count {M : G.Subgraph} (hM : M.IsMatching)
    (hone : M.verts.ncard + 1 = Fintype.card V) :
    (inducedCompFinsets G (gallaiD G)).card = (gallaiA G).card + 1 := by
  have hcount := (edmonds_gallai_decomposition G).2.2.2
  have hsize := maximum_size (near_perfect_max hM hone)
  rw [hM.ncard_verts_eq_two_mul, hsize] at hone
  omega

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- In a split graph the free matching misses exactly the two terminals.
Given a perfect matching, Berge's lemma supplies a simple alternating
path joining them in one of the two orientations. -/
theorem terminal_path {M P : G.Subgraph} (hM : M.IsMatching) (hP : P.IsPerfectMatching)
    {s t : V} (uncovered : ∀ v, v ∉ M.verts ↔ v = s ∨ v = t) :
    (∃ p : G.Walk s t, IsAugmentingPath M p) ∨
    (∃ p : G.Walk t s, IsAugmentingPath M p) := by
  have hlt : M.verts.ncard < P.verts.ncard := by
    refine Set.ncard_lt_ncard ?_ (Set.toFinite _)
    refine ⟨fun x _ => hP.2 x, fun h => ?_⟩
    exact (uncovered s).mpr (.inl rfl) (h (hP.2 s))
  obtain ⟨u,v,p,hp⟩ := hM.exists_isAugmentingPath_of_ncard_lt hP.1 hlt
  rcases (uncovered u).mp hp.start_notMem with rfl | rfl <;>
    rcases (uncovered v).mp hp.end_notMem with h | h <;> subst_vars
  · exact False.elim (hp.ne rfl)
  · exact Or.inl ⟨p,hp⟩
  · exact Or.inr ⟨p,hp⟩
  · exact False.elim (hp.ne rfl)

/-- A maximum matching on a specified vertex set in the fixed ambient
graph. This avoids changing the vertex type after each successful ear. -/
def MaxOn (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (M : Finset (Sym2 V)) : Prop :=
  IsEdgeMatching G M ∧ matchedFinset M ⊆ S ∧
  ∀ C, IsEdgeMatching G C → matchedFinset C ⊆ S → C.card ≤ M.card

/-- The potential drops by the full price of a successful ear. S and U
are sets of representatives. The numbers n and t count blocks. -/
theorem pay_ear {M M' : Finset (Sym2 V)} {S U : Finset V} (hU : U ⊆ S)
    (h : MaxOn G S M) (h' : MaxOn G (S \ U) M')
    (save : (∃ x ∈ U, x ∉ matchedFinset M) ∨ (∃ x ∈ U, ∃ y ∈ U, s(x,y) ∈ M))
    {n t : ℕ} (ht : t ≤ n) :
    (n - t + (S \ U).card - M'.card) + (t + 1) ≤ n + S.card - M.card := by
  have hkeep : matchedFinset (M \ lost M U) ⊆ S \ U := by
    intro x hx
    obtain ⟨hu,e,he,hxe⟩ := mem_filter.mp hx
    obtain ⟨hem,hnot⟩ := mem_sdiff.mp he
    exact mem_sdiff.mpr ⟨h.2.1 (mem_filter.mpr ⟨hu,e,hem,hxe⟩),
      fun hu' => hnot (mem_filter.mpr ⟨hem,x,hu',hxe⟩)⟩
  have hle := h'.2.2 _ (edgeMatching_subset h.1 sdiff_subset) hkeep
  have hsum : (M \ lost M U).card + (lost M U).card = M.card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  have he := lost_saving h.1 save
  have hsub := card_le_card h'.2.1
  rw [matchedFinset_card_eq_two_mul h'.1] at hsub
  exact payment (Nat.sub_add_cancel ht).symm (card_sdiff_add_card_eq_card hU).symm
    (by omega) (by omega)

end MAP.Matching
