/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Solver
public import MAP.RevExchangeRun
public import MAP.RevCompress
public import MAP.RevEarBudget

/-!
# The cost of the computed expansion is the minimum number of even ears

Compressing any competing expansion along the computed descent pays
for every step. Conversely, the graph produced by the ascent realizes
the sum of the step costs. Projection then gives the minimum number of
even ears at every root.
-/

@[expose] public section
namespace MAP.Backend

open Finset MAP.Twins MAP.Backend.Separator
open Cslib.Combinatorics.HamiltonianAndGallai
open Cslib.Complexity Turing.MultiTapeTM

/-- A competing expansion with an arbitrary number of representatives
per vertex must pay for the entire computed contraction sequence. -/
theorem descent_lower (G : Cslib.Complexity.Graph) (conn : G.induced.Connected)
    {n : ℕ} (h : Expandable G.induced univ n) : descentCost G ≤ n := by
  by_cases hs : stopTest G = true
  · rw [descentCost_stop G hs]
    by_cases hc : IsFactorCritical G.induced
    · simp [localPlan,(criticalTest_spec G conn).mpr hc]
    obtain ⟨P,_,_,_,ht⟩ := localPlan_piece G conn hc
    rw [ht,List.length_replicate]
    exact (P.compress h).1
  · rw [descentCost_step G conn hs]
    have hn := mt (stopTest_of_critical G conn) hs
    obtain ⟨P,_,_,hX,ht⟩ := localPlan_piece G conn hn
    obtain ⟨le,small⟩ := P.compress h
    rw [← hX] at small
    have hnext := expandable_of_iso (nextGraphIso G conn hs).symm small
    have bound := descent_lower _ (nextGraph_connected G conn) hnext
    rw [ht,List.length_replicate]
    omega
termination_by G.distinctVertices.length
decreasing_by exact nextGraph_decrease G conn hs

variable (G : Cslib.Complexity.Graph)

/-- The upper bound uses the graph and projection actually computed. -/
theorem computed_minimum (conn : G.induced.Connected) :
    Expandable G.induced univ (descentCost G) ∧
      ∀ k, Expandable G.induced univ k → descentCost G ≤ k := by
  obtain ⟨hc,hs,hadj,hn,_⟩ := expansionGraph_spec G conn
  refine ⟨⟨_,_,_,_,_,expansionMap G conn,hc,image_univ_of_surjective hs,hadj,?_⟩,
    fun _ => descent_lower G conn⟩
  rw [card_univ,hn]

/-- The output is the optimal count, in unary. For any specified root
there exists a decomposition attaining this count. -/
theorem minimum_even_ears_polytime :
    ComputableInPolyTime descentCost encGraph encUnary ∧
    ∀ J : Cslib.Complexity.Graph, J.induced.Connected →
      ∀ r, RevEar.Minimum J.induced r (descentCost J) :=
  ⟨descentCost_polytime,fun J h r => (RevEar.minimum_iff r).mpr (computed_minimum J h)⟩

/-- On the original block graph, the actual representative graph has
exactly one extra vertex per even ear of a minimum decomposition.
The support D gives a second realization with at most one copy per
block and none at the chosen root. This holds also for a single block. -/
theorem computed_block_minimum (I : Input) (h : Valid I) (hi : (network I h).IsInstance)
    (r : (network I h).Block) :
    let Q := (network I h).blockGraph hi.2.1
    let k := descentCost (blockGraph I)
    RevEar.Minimum Q r k ∧
    Fintype.card (Rep I) = Fintype.card (network I h).Block + k ∧
    (∃ D : Finset (network I h).Block, r ∉ D ∧ D.card = k ∧
      RevEar.Critical Q univ D) ∧
    ∀ x : Entry I.2.2 → ℝ, (∀ e, 0 ≤ x e) → (network I h).CutBounds x →
      (k : ℝ) ≤ (∑ e, x e) - Fintype.card (network I h).Block + 1 := by
  obtain ⟨hc,hs,hadj,hn,_,hb⟩ := computed_block_expansion I h hi
  have he : Expandable ((network I h).blockGraph hi.2.1) univ (descentCost (blockGraph I)) := by
    refine ⟨Rep I,_,_,_,_,repBlock I h hi,hc,image_univ_of_surjective hs,hadj,?_⟩
    rw [card_univ,hn]
  have hm := (RevEar.minimum_iff r).mpr ⟨he,fun _ e =>
    descent_lower _ (encoded_block_connected I h hi) (expandable_of_iso (blockIso I h hi.2.1) e)⟩
  obtain ⟨D,_,hr,hd,hfc⟩ := hm.1.critical
  exact ⟨hm,hn,⟨D,hr,hd,hfc⟩,hb⟩

/-- Theorem 4.1 with the exact minimum. The input is just the encoded
graph. The output supplies the expanded graph, the list naming its
original vertices, and the number of copies. The same count is optimal
for every choice of root and satisfies all cut comparisons. -/
theorem optimal_expansion_polytime :
    ComputableInPolyTime (fun J => ((expansionGraph J, expansionNames J), descentCost J))
      encGraph (encProd (encProd encGraph encNames) encUnary) ∧
    ∀ (J : Cslib.Complexity.Graph) (h : J.induced.Connected),
      let K := (expansionGraph J).induced
      let π := expansionMap J h
      let k := descentCost J
      IsFactorCritical K ∧ Function.Surjective π ∧
      (∀ a b, K.Adj a b ↔ a ≠ b ∧ (π a = π b ∨ J.induced.Adj (π a) (π b))) ∧
      Fintype.card {i // i ∈ (expansionGraph J).vertices} =
        Fintype.card {i // i ∈ J.vertices} + k ∧
      Budget J.induced k ∧ (∀ r, RevEar.Minimum J.induced r k) ∧
      ∀ n, Expandable J.induced univ n → k ≤ n := by
  refine ⟨(expansionGraph_polytime.prod expansionNames_polytime).prod descentCost_polytime,?_⟩
  intro J h
  obtain ⟨hc,hs,hadj,hn,hb⟩ := expansionGraph_spec J h
  exact ⟨hc,hs,hadj,hn,hb,minimum_even_ears_polytime.2 J h,fun _ => descent_lower J h⟩

end MAP.Backend
