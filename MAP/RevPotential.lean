/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.EarPayment

/-!
# Monotonicity of the matching cost under deletion

An induced subgraph of a graph with a perfect matching has matching
cost at most half the order of the larger graph. The initial bound of
Section 6 follows by deleting just one representative of the root.
-/

@[expose] public section
namespace MAP.Revised

open Finset MAP.Matching Cslib.Combinatorics.HamiltonianAndGallai

variable {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S T : Finset V}

/-- One matching edge at most is lost per deleted vertex. -/
theorem potential_mono (G : SimpleGraph V) [DecidableRel G.Adj] (h : S ⊆ T) (n : ℕ) :
    potential G S n ≤ potential G T n := by
  obtain ⟨M,hm,hM⟩ := exists_maxOn_of_induce G T
  obtain ⟨N,hn,hN⟩ := exists_maxOn_of_induce G S
  have hrem : matchedFinset (M \ lost M (T \ S)) ⊆ S := by
    intro x hx
    obtain ⟨ht,hd⟩ := mem_sdiff.mp (covered_remainder hm.2.1 (T \ S) hx)
    exact Classical.byContradiction fun hs => hd (mem_sdiff.mpr ⟨ht,hs⟩)
  have keep := hn.2.2 _ (edgeMatching_subset hm.1 sdiff_subset) hrem
  have del := lost_le hm.1 (T \ S)
  have h₁ := card_sdiff_add_card_eq_card h
  have h₂ : (M \ lost M (T \ S)).card + (lost M (T \ S)).card = M.card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  unfold potential
  rw [← hM,← hN]
  omega

/-- Apply the deletion bound to the perfect matching left by removing
one representative. Other representatives of that block are irrelevant. -/
theorem initial_potential (fc : IsFactorCritical G) (hS : S ≠ univ)
    {m z : ℕ} (size : Fintype.card V = m + z) (hm : 1 ≤ m) :
    2 * potential G S (m - 1) + 3 ≤ 3 * m + z := by
  obtain ⟨r,hr⟩ : ∃ r : V, r ∉ S := by
    by_contra! h
    exact hS (eq_univ_of_forall h)
  have sub : S ⊆ univ.erase r := by
    intro x hx
    exact mem_erase.mpr ⟨fun h => hr (h ▸ hx),mem_univ _⟩
  have h := potential_mono G sub (m - 1)
  obtain ⟨P,hp,hmatch⟩ := ((factorCritical_iff G).mp fc).2 r
  obtain ⟨N,hn,hN⟩ := exists_maxOn_of_induce G (univ.erase r)
  have bound := hn.2.2 P hp hmatch.subset
  have hs := card_erase_add_one (mem_univ r)
  rw [card_univ] at hs
  have he := matchedFinset_card_eq_two_mul hp
  rw [hmatch] at he
  unfold potential at h ⊢
  rw [← hN] at h
  omega

end MAP.Revised
