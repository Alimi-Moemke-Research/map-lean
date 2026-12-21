/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Gallai
public import MAP.RootAssignment

/-! # Gallai–Edmonds in a connected graph -/

@[expose] public section
namespace MAP.Gallai

open Finset SimpleGraph
open Cslib.Combinatorics.HamiltonianAndGallai

variable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableRel G.Adj] [DecidableEq V] in
/-- A nonempty set closed under adjacency spans a connected graph. -/
theorem eq_univ_of_closed (hc : G.Connected) {K : Finset V} (hne : K.Nonempty)
    (closed : ∀ a ∈ K, ∀ b, G.Adj a b → b ∈ K) : K = univ := by
  have preserve {a b} (w : G.Walk a b) (ha : a ∈ K) : b ∈ K := by
    induction w with
    | nil => exact ha
    | cons h _ ih => exact ih (closed _ ha _ h)
  obtain ⟨a,ha⟩ := hne
  refine eq_univ_of_forall (fun b => ?_)
  obtain ⟨w⟩ := hc.preconnected a b
  exact preserve w ha

/-- If the separator is empty, the presence of just one exposed
vertex forces the whole connected graph to be factor-critical. -/
theorem factorCritical_of_empty_separator (hc : G.Connected)
    (hD : (gallaiD G).Nonempty) (hA : gallaiA G = ∅) : IsFactorCritical G := by
  rw [← biUnion_components G (gallaiD G)] at hD
  obtain ⟨v,hv⟩ := hD
  obtain ⟨K,hK,_⟩ := mem_biUnion.mp hv
  have heq : K = univ := by
    refine eq_univ_of_closed G hc (mem_inducedCompFinsets_props G _ hK).nonempty ?_
    intro a ha b hab
    by_contra hb
    have := exits G hK ha hb hab
    simp [hA] at this
  subst K
  exact (Matching.factorCritical_iff G).mpr ⟨hc.nonempty,
    fun v => delete_in_component G hK (mem_univ v)⟩

/-- Section 5 can invoke the allowed-edge lemma whenever the connected
graph is not already factor-critical. -/
theorem exists_nonexposable (hc : G.Connected) (h : ¬ IsFactorCritical G) :
    ∃ v, v ∉ gallaiD G := by
  by_contra! h'
  obtain ⟨v⟩ := hc.nonempty
  refine h (factorCritical_of_empty_separator G hc ⟨v,h' v⟩ ?_)
  exact eq_empty_of_forall_notMem fun a ha =>
    disjoint_left.mp (gallai_partition_props G).disjoint_DA (h' a) ha

/-- In Section 6 the free matching witnesses that some vertex is
exposable, so failure of factor-criticality gives a genuine separator. -/
theorem separator_nonempty (hc : G.Connected) (h : ¬ IsFactorCritical G)
    {M : Finset (Sym2 V)} (hm : IsEdgeMatching G M)
    (hone : 2 * M.card + 1 = Fintype.card V) : (gallaiA G).Nonempty := by
  have hlt : (matchedFinset M).card < (univ : Finset V).card := by
    rw [matchedFinset_card_eq_two_mul hm, card_univ]
    omega
  obtain ⟨v, _, hv⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hD := (mem_gallaiD_iff G v).mpr ⟨M,Matching.near_perfect_edge_max hm hone,hv⟩
  exact ne_empty_iff_nonempty.mp fun hA =>
    h (factorCritical_of_empty_separator G hc ⟨v,hD⟩ hA)

end MAP.Gallai
