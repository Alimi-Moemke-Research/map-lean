/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.CompressLaw
public import MAP.WeightedMatroid

/-!
# A small distribution meeting disjoint pairs and rank lower bounds
-/

@[expose] public section
namespace MAP.Weighted
open Finset

theorem pair_decomposition_sparse {E : Type} [Fintype E] [DecidableEq E]
    (r : Finset E → ℕ) (K : Finset (Finset E))
    (hs : ∀ A B, r A + r B ≤ r (A ∩ B) + r (A ∪ B))
    (hr : ∀ A, 2 * r A ≤ A.card)
    (hk : ∀ A ∈ K, A.card = 2)
    (hd : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → Disjoint A B) :
    ∃ (I : Type) (s : Finset I) (μ : I → ℝ) (T : I → Finset E),
      s.card ≤ Fintype.card E + 1 ∧ (∀ i ∈ s, 0 < μ i) ∧ (∑ i ∈ s, μ i) = 1 ∧
      (∀ e, (∑ i ∈ s, if e ∈ T i then μ i else 0) = 1 / 2) ∧
      (∀ i ∈ s, ∀ A, r A ≤ (A ∩ T i).card) ∧
      (∀ i ∈ s, ∀ A ∈ K, (A ∩ T i).Nonempty) := by
  obtain ⟨I,s,μ,L,hp,ht,hm,hl,hh⟩ := pair_decomposition r K hs hr hk hd
  obtain ⟨t,ν,hsub,hcard,hn,h1,he⟩ := compress_law s μ L hp ht
  exact ⟨I,t,ν,L,hcard,hn,h1,fun e => (he e).trans (hm e),
    fun i hi => hl i (hsub hi), fun i hi => hh i (hsub hi)⟩

end MAP.Weighted
