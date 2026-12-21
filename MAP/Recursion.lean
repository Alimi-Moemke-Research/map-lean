/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Allowed
public import MAP.LocalTwins
public import MAP.Mass
import Mathlib.Tactic.Linarith

/-!
# Recursion for the true-twin expansion

The subproblem contracts a separator and its confined components. Its
vertex type changes at every iteration, so we induct on a common natural
upper bound on the number of vertices. The expansion is independent of
the weights. Each cost certificate quantifies over all admissible weights
only after the copy budget has been chosen.
-/

@[expose] public section

namespace MAP.Twins
open Finset SimpleGraph MAP.Separator MAP.Matching MAP.Mass MAP.Contraction
open Cslib.Combinatorics.HamiltonianAndGallai Cslib.Multigraph Cslib.WeightedCut

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A factor-critical expansion of the specified induced subgraph, with
at most n extra vertices. Every fibre is a clique of true twins. -/
def Expandable (G : SimpleGraph V) (S : Finset V) (n : ℕ) : Prop :=
  ∃ (U : Type) (_f : Fintype U) (_d : DecidableEq U) (K : SimpleGraph U)
    (_k : DecidableRel K.Adj) (π : U → V),
    IsFactorCritical K ∧ univ.image π = S ∧
    (∀ a b, K.Adj a b ↔ a ≠ b ∧ (π a = π b ∨ G.Adj (π a) (π b))) ∧
    Fintype.card U ≤ S.card + n

theorem expandable_zero (hc : IsFactorCritical G) : Expandable G univ 0 := by
  refine ⟨V, inferInstance, inferInstance, G, inferInstance, id, hc, by simp, ?_, by simp⟩
  intro a b
  exact ⟨fun h => ⟨h.ne, .inr h⟩, fun h => h.2.resolve_left h.1⟩

/-- A separator and factor-critical pieces with the hypotheses of the
two Hall arguments in Section 5. All the data depend only on G. -/
structure Piece (G : SimpleGraph V) [DecidableRel G.Adj] where
  D : Finset (Finset V)
  F : Finset V
  minimal : Minimal D (neighborhood G) F
  pairwise : (D : Set (Finset V)).PairwiseDisjoint id
  disjoint : ∀ L ∈ D, Disjoint F L
  neighbors : ∀ L ∈ D, (neighborhood G L).Nonempty
  critical : ∀ L ∈ D, ∀ w ∈ L, ∃ M, IsEdgeMatching G M ∧ matchedFinset M = L.erase w

theorem exists_piece (conn : G.Connected) (hn : ¬ IsFactorCritical G) : Nonempty (Piece G) := by
  obtain ⟨i,hi⟩ := Gallai.exists_nonexposable G conn hn
  obtain ⟨A,C,D,F,hb,hN,hFA,hmin,_⟩ := allowed_edges conn hi
  refine ⟨⟨D,F,hmin,hb.pairwise,?_,hN,hb.critical⟩⟩
  intro L hL
  exact (disjoint_biUnion_right ..).mp (hb.ad.mono_left hFA) L hL

namespace Piece

variable (P : Piece G)

/-- Components whose external neighborhoods are contained in F. -/
def H := confined P.D (neighborhood G) P.F

/-- The subgraph to be expanded first. -/
def X := P.F ∪ P.H.biUnion id

/-- The number of additional separator vertices. -/
def cost := P.H.card - P.F.card + 1

theorem nonempty : P.X.Nonempty :=
  P.minimal.nonempty.mono subset_union_left

theorem H_subset : P.H ⊆ P.D := filter_subset _ _

theorem H_pairwise : (P.H : Set (Finset V)).PairwiseDisjoint id :=
  fun _ h _ h' hne => P.pairwise (P.H_subset h) (P.H_subset h') hne

theorem H_disjoint : ∀ L ∈ P.H, Disjoint P.F L :=
  fun _ h => P.disjoint _ (P.H_subset h)

theorem H_nonempty : ∀ L ∈ P.H, L.Nonempty := by
  intro L hL
  obtain ⟨a,ha⟩ := P.neighbors _ (P.H_subset hL)
  obtain ⟨_,v,hv,_⟩ := mem_neighborhood.mp ha
  exact ⟨v,hv⟩

theorem H_exits : ∀ L ∈ P.H, ∀ v ∈ L, ∀ a, G.Adj v a → a ∉ L → a ∈ P.F := by
  intro L hL v hv a ha hn
  exact (mem_filter.mp hL).2 (mem_neighborhood.mpr ⟨hn,v,hv,ha.symm⟩)

theorem order : Fintype.card (Mass.Quotient P.X) + P.cost ≤ Fintype.card V :=
  order_budget P.minimal.nonempty P.minimal.large P.H_pairwise P.H_disjoint P.H_nonempty

theorem decrease : Fintype.card (Mass.Quotient P.X) < Fintype.card V := by
  have ho := P.order
  unfold cost at ho
  omega

theorem weight (w : G.edgeSet → ℝ) (hw : ∀ e, 0 ≤ w e)
    (hcut : ∀ S, IsNonTrivialCut S →
      2 ≤ ∑ e ∈ edgeCut (fun e : G.edgeSet => e.val) S, w e) :
    (P.X.card : ℝ) + ↑(P.H.card - P.F.card) ≤
      ∑ e ∈ internal (fun e : G.edgeSet => e.val) P.X, w e :=
  internal_lower_simple G w hw hcut P.minimal.nonempty P.minimal.large
    P.H_pairwise P.H_disjoint P.H_nonempty P.H_exits

end Piece

omit [Fintype V] [DecidableRel G.Adj] in
/-- Each adjacency either collapses or survives in the quotient. -/
theorem adj_collapse (X : Finset V) {a b : V} (hab : G.Adj a b)
    (hne : collapse X a ≠ collapse X b) :
    (contractGraph G X).Adj (collapse X a) (collapse X b) := by
  refine toSimpleGraph_adj.mpr ⟨hne, ⟨⟨s(a,b),G.mem_edgeSet.mpr hab⟩,?_⟩,rfl⟩
  exact mt Sym2.mk_isDiag_iff.mp hne

omit [Fintype V] [DecidableRel G.Adj] in
theorem connected_collapse (conn : G.Connected) {X : Finset V} (hne : X.Nonempty) :
    (contractGraph G X).Connected := by
  have preserve {a b : V} (w : G.Walk a b) :
      (contractGraph G X).Reachable (collapse X a) (collapse X b) := by
    induction w with
    | nil => exact .rfl
    | @cons a b c hab _ ih =>
      by_cases he : collapse X a = collapse X b
      · rwa [he]
      · exact (adj_collapse X hab he).reachable.trans ih
  refine ⟨?_⟩
  intro u v
  obtain ⟨a,rfl⟩ := collapse_surjective hne u
  obtain ⟨b,rfl⟩ := collapse_surjective hne v
  obtain ⟨w⟩ := conn a b
  exact preserve w

/-- A fixed cost certificate for all feasible real edge weights. -/
def Budget (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) : Prop :=
  n + 1 ≤ Fintype.card V ∧
  ∀ w : G.edgeSet → ℝ, (∀ e, 0 ≤ w e) →
    (∀ S, IsNonTrivialCut S → 2 ≤ ∑ e ∈ edgeCut (fun e : G.edgeSet => e.val) S, w e) →
    (n : ℝ) ≤ (∑ e, w e) - Fintype.card V + 1

theorem budget_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 2 ≤ Fintype.card V) : Budget G 0 := by
  refine ⟨by omega, fun w _ hcut => ?_⟩
  have h := order_le_weight (fun e : G.edgeSet => e.val) w
    (fun e => G.not_isDiag_of_mem_edgeSet e.property) hn hcut
  rw [Nat.cast_zero]
  linarith

theorem Piece.budget_full (P : Piece G) (hX : P.X = univ) : Budget G P.cost := by
  constructor
  · have ho := P.order
    have hl := Fintype.card_pos_iff.mpr (show Nonempty (Mass.Quotient P.X) from ⟨none⟩)
    omega
  · intro w hw hcut
    rw [cost,Nat.cast_add,Nat.cast_one]
    exact full_budget (fun e : G.edgeSet => e.val) w P.X hw hX (P.weight w hw hcut)

theorem Piece.budget_lift (P : Piece G) {n : ℕ} (h : Budget (contractGraph G P.X) n) :
    Budget G (P.cost + n) := by
  constructor
  · have ho := P.order
    have hq := h.1
    omega
  · intro w hw hcut
    obtain ⟨y,hy,hstep,hcut'⟩ :=
      contractGraph_weights G P.X w hw hcut P.nonempty (P.weight w hw hcut)
    rw [cost, Nat.cast_add, Nat.cast_add, Nat.cast_one]
    linarith [h.2 y hy hcut']

/-- The two Hall cases give exactly the required expansion on X. -/
theorem Piece.expansion (P : Piece G) : Expandable G P.X P.cost := by
  obtain ⟨b,hb⟩ := P.minimal.nonempty
  have hbX : b ∈ P.X := mem_union_left _ hb
  have hsize : P.F.card ≤ P.H.card := P.minimal.large
  have ht : P.cost = P.H.card + 1 - P.F.card := by unfold cost; omega
  have hfc : ∀ L ∈ P.H, IsFactorCritical (G.induce (L : Set V)) := by
    intro L hL
    exact (factorCritical_induce_iff G L).mpr ⟨P.H_nonempty L hL, P.critical L (P.H_subset hL)⟩
  let S := expanded P.X P.cost
  let K := (graph G b P.cost).induce (S : Set (V ⊕ Fin P.cost))
  have hk : IsFactorCritical K := local_factorCritical P.minimal (H := P.H) rfl P.H_pairwise
    ((disjoint_biUnion_right ..).mpr P.H_disjoint) hfc
    (fun L hL => P.neighbors L (P.H_subset hL)) hb ht
  let π : ↥S → V := fun a => project b P.cost a.val
  refine ⟨↥S, inferInstance, inferInstance, K, inferInstance, π, hk, ?_, ?_, ?_⟩
  · have him : univ.image π = S.image (project b P.cost) := by
      ext v
      constructor
      · intro hv
        obtain ⟨u,_,rfl⟩ := mem_image.mp hv
        exact mem_image.mpr ⟨u.val,u.property,rfl⟩
      · intro hv
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
        exact mem_image.mpr ⟨⟨u,hu⟩,mem_univ _,rfl⟩
    exact him.trans (expanded_image hbX)
  · intro a b
    exact and_congr_left' (not_congr Subtype.val_inj)
  · rw [Fintype.card_coe, show S = expanded P.X P.cost from rfl, expanded_card]

/-- The part of Lemma 5.1 needed at the recursive step. -/
def LiftExpansion : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {X : Finset V} {c d : ℕ}, X.Nonempty → X ≠ univ → Expandable G X c →
      Expandable (contractGraph G X) univ d → Expandable G univ (c + d)

/-- Structural Theorem 4.1 reduced to
Lemma 5.1. The proof uses one smaller graph in each recursive step. -/
theorem expansion_of_lift (liftStep : LiftExpansion)
    (conn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ∃ n, Expandable G univ n ∧ Budget G n := by
  suffices claim : ∀ k : ℕ, ∀ {U : Type} [Fintype U] [DecidableEq U]
      {J : SimpleGraph U} [DecidableRel J.Adj], J.Connected → 2 ≤ Fintype.card U →
      Fintype.card U ≤ k → ∃ n, Expandable J univ n ∧ Budget J n from
    claim (Fintype.card V) conn hn le_rfl
  intro k
  induction k with
  | zero =>
    intro U _ _ J _ _ hu hk
    omega
  | succ k ih =>
    intro U _ _ J _ hJ hu hk
    by_cases hc : IsFactorCritical J
    · exact ⟨0, expandable_zero hc, budget_zero J hu⟩
    obtain ⟨P⟩ := exists_piece hJ hc
    have he := P.expansion
    by_cases hfull : P.X = univ
    · exact ⟨P.cost, hfull ▸ he, P.budget_full hfull⟩
    have hs : Fintype.card (Mass.Quotient P.X) ≤ k := by
      have hd := P.decrease
      omega
    obtain ⟨n,hexp,hbudget⟩ := ih (connected_collapse hJ P.nonempty)
      (two_le_card_quotient P.X hfull) hs
    exact ⟨P.cost + n, liftStep P.nonempty hfull he hexp, P.budget_lift hbudget⟩


/-- Application of the recursion to MAP. The single fixed graph K has
at most 2m - 1 vertices. Its actual number of additional representatives
satisfies the LP bound for every nonnegative admissible weighting. -/
theorem block_expansion_of_lift (liftStep : LiftExpansion)
    {F E : Type} [Fintype F] [Fintype E] [DecidableEq F] [DecidableEq E]
    (N : Network V F E) (hN : N.IsInstance) (hm : 2 ≤ Fintype.card N.Block) :
    ∃ (U : Type) (_f : Fintype U) (_d : DecidableEq U) (K : SimpleGraph U)
      (_k : DecidableRel K.Adj) (π : U → N.Block) (Z : ℕ),
      IsFactorCritical K ∧ Function.Surjective π ∧
      (∀ a b, K.Adj a b ↔ a ≠ b ∧ (π a = π b ∨ (N.blockGraph hN.2.1).Adj (π a) (π b))) ∧
      Fintype.card U = Fintype.card N.Block + Z ∧
      Fintype.card U + 1 ≤ 2 * Fintype.card N.Block ∧
      ∀ x : E → ℝ, (∀ e, 0 ≤ x e) → N.CutBounds x →
        (Z : ℝ) ≤ (∑ e, x e) - Fintype.card N.Block + 1 := by
  obtain ⟨n,⟨U,fin,dec,K,adj,π,hk,hπ,hgraph,hsize⟩,hb⟩ :=
    expansion_of_lift liftStep (N.blockGraph_connected hN.2.1 hN) hm
  let Z := Fintype.card U - Fintype.card N.Block
  have hlo : (univ.image π).card ≤ (univ : Finset U).card := card_image_le
  rw [hπ,card_univ,card_univ] at hlo
  rw [card_univ] at hsize
  have hn := hb.1
  refine ⟨U,fin,dec,K,adj,π,Z,hk,?_,hgraph,by unfold Z; omega,by omega,?_⟩
  · intro b
    obtain ⟨a,_,ha⟩ := mem_image.mp (show b ∈ univ.image π by rw [hπ]; exact mem_univ _)
    exact ⟨a,ha⟩
  · intro x hx hcut
    obtain ⟨w, hw, hmass, hwcut⟩ := N.blockGraph_weights hN.2.1 hx hcut
    have hz : (Z : ℝ) ≤ n := by
      exact_mod_cast (show Z ≤ n by unfold Z; omega)
    linarith [hb.2 w hw hwcut]

end MAP.Twins
