/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.RevLiftLocal
public import MAP.RevLiftGraph
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The elementary one-copy proof of the expansion bound

Each recursive step chooses a balanced family by the assignment exchange.
Only one new representative is needed locally. The contraction loses at
least the order of the chosen set in every feasible weighting, paying
for this one copy. Lifting uses the surviving alternating suffix.
-/

@[expose] public section
namespace MAP.RevLift

open Finset MAP.Matching MAP.Twins MAP.Mass MAP.RevExchange
open Cslib.Combinatorics.HamiltonianAndGallai Cslib.Multigraph Cslib.WeightedCut

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A nonempty piece, a one-copy expansion and a weight certificate.
The set and expansion are chosen before the weights are quantified. -/
theorem paid_piece (conn : G.Connected) (hn : ¬ IsFactorCritical G) :
    ∃ X : Finset V, X.Nonempty ∧ Expandable G X 1 ∧
      Fintype.card (Mass.Quotient X) < Fintype.card V ∧
      ∀ w : G.edgeSet → ℝ, (∀ e, 0 ≤ w e) →
        (∀ S, IsNonTrivialCut S → 2 ≤ ∑ e ∈ edgeCut (fun e : G.edgeSet => e.val) S, w e) →
        (X.card : ℝ) ≤ ∑ e ∈ internal (fun e : G.edgeSet => e.val) X, w e := by
  obtain ⟨F,H,hF,hp,hd,hfc,hexit,⟨g,hg⟩,hex⟩ := exchange_family conn hn
  have heq : F.card = H.card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr g
  have hdis : ∀ L ∈ H, Disjoint F L := (disjoint_biUnion_right ..).mp hd
  have hne (L) (hL : L ∈ H) : L.Nonempty :=
    ((factorCritical_induce_iff G L).mp (hfc L hL)).1
  obtain ⟨b,hb⟩ := hF
  have hF : F.Nonempty := ⟨b,hb⟩
  have hbx : b ∈ F ∪ H.biUnion id := mem_union_left _ hb
  refine ⟨F ∪ H.biUnion id,⟨b,hbx⟩,expandable_one hbx (one_copy hp hd hfc g hg hex hb),?_,?_⟩
  · have h := order_budget hF heq.le hp hdis hne
    omega
  · intro w hw hcut
    have h := internal_lower_simple G w hw hcut hF heq.le hp hdis hne
      (fun L hL v hv a ha hn => hexit L hL (mem_neighborhood.mpr ⟨hn,v,hv,ha.symm⟩))
    simpa only [heq,Nat.sub_self,Nat.cast_zero,add_zero] using h

/-- Theorem 4.1 via one local copy at each contraction and the
surviving suffix of a matching exchange at each lift. -/
theorem expansion (conn : G.Connected) (hn : 2 ≤ Fintype.card V) :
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
    · exact ⟨0,expandable_zero hc,budget_zero J hu⟩
    obtain ⟨X,hx,hlocal,hlt,hmass⟩ := paid_piece hJ hc
    by_cases hfull : X = univ
    · refine ⟨1,hfull ▸ hlocal,hu,?_⟩
      intro w hw hcut
      have h := hmass w hw hcut
      have hall := h.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun e _ _ => hw e)
      rw [hfull,card_univ] at hall
      rw [Nat.cast_one]
      linarith
    obtain ⟨d,houter,hbound⟩ := ih (connected_collapse hJ hx)
      (two_le_card_quotient X hfull) (by omega)
    refine ⟨1 + d,liftExpansion hx hfull hlocal houter,?_,?_⟩
    · have := hbound.1
      omega
    · intro w hw hcut
      obtain ⟨y,hy,hstep,hcut'⟩ := contractGraph_weights J X w hw hcut hx (p := 0)
        (by simpa using hmass w hw hcut)
      rw [Nat.cast_add,Nat.cast_one]
      linarith [hbound.2 y hy hcut']

/-- Application of the recursion to MAP. The single fixed graph K has
at most 2m - 1 vertices. Its actual number of additional representatives
satisfies the LP bound for every nonnegative admissible weighting. -/
theorem block_expansion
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
    expansion (N.blockGraph_connected hN.2.1 hN) hm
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

end MAP.RevLift
