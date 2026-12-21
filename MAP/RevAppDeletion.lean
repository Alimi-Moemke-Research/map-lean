/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.WeightedComponents
public import MAP.WeightedCompact
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Appendix H: the distribution on deleted labels

The existing decomposition works with retained links T. Taking complements
gives the deletion formulation, including the cographic inequalities on
all label sets B. Counting components with the fixed edges present avoids
a separate contraction and retains labels that would become loops.
-/

@[expose] public section
namespace MAP.Weighted

open Finset MAP.BridgeRank Cslib.WeightedCut

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : Network V F E)

/-- Twice the rank inequality for the all-halves vector, with no division
or subtraction in the natural numbers. -/
theorem deletion_half (hs : HalfSafe G) (B : Finset E) :
    B.card + 2 * (components G Bᶜ).card ≤ 2 * (B.card + 1) := by
  have h := componentRank_half G hs B
  unfold componentRank at h
  omega

/-- A distribution of deletions with half marginals, satisfying both
families of independence inequalities and leaving a connected graph. -/
theorem deletion_distribution (hs : HalfSafe G) (K : Finset (Finset E))
    (hk : ∀ A ∈ K, A.card = 2)
    (hd : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → Disjoint A B) :
    ∃ (I : Type) (s : Finset I) (μ : I → ℝ) (D : I → Finset E),
      s.card ≤ Fintype.card E + 1 ∧ (∀ i ∈ s, 0 < μ i) ∧ (∑ i ∈ s, μ i) = 1 ∧
      (∀ e, (∑ i ∈ s, if e ∈ D i then μ i else 0) = 1 / 2) ∧
      (∀ i ∈ s, ∀ B, (B ∩ D i).card + (components G Bᶜ).card ≤ B.card + 1) ∧
      (∀ i ∈ s, ∀ A ∈ K, (A ∩ D i).card ≤ 1) ∧
      (∀ i ∈ s, ∀ S, IsNonTrivialCut S → 1 ≤ cutCount G (D i)ᶜ S) := by
  obtain ⟨I,s,μ,T,hcard,hp,ht,hm,hr,hpair⟩ :=
    pair_decomposition_sparse (componentRank G) K (componentRank_supermodular G)
      (componentRank_half G hs) hk hd
  refine ⟨I,s,μ,fun i => (T i)ᶜ,hcard,hp,ht,?_,?_,?_,?_⟩
  · intro e
    have hsum : (∑ i ∈ s, if e ∈ (T i)ᶜ then μ i else 0) +
        (∑ i ∈ s, if e ∈ T i then μ i else 0) = ∑ i ∈ s, μ i := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => by by_cases h : e ∈ T i <;> simp [h]
    linarith only [hsum,ht,hm e]
  · intro i hi B
    have h := hr i hi B
    unfold componentRank at h
    rw [← sdiff_eq_inter_compl]
    have := card_inter_add_card_sdiff B (T i)
    omega
  · intro i hi A ha
    rw [← sdiff_eq_inter_compl]
    have h := card_pos.mpr (hpair i hi A ha)
    have h' := card_inter_add_card_sdiff A (T i)
    rw [hk A ha] at h'
    omega
  · intro i hi
    rw [compl_compl]
    exact connected_of_componentRank G _ (hr i hi)

end MAP.Weighted
