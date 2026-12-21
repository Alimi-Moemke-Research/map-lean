/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.WeightedShortWeak
import Mathlib.Data.Finset.Max

/-!
# Selecting weak vertices for the three-of-five coloring

Start with one color class on the nonisolated vertices of the bipartite
remainder. Extend it to a maximal independent set in the whole graph.
This adds isolated vertices and one vertex from each triangle. Every
edge missed by the selection completes a triangle with a selected vertex.
-/

@[expose] public section
noncomputable section
namespace MAP.Weighted.WeakSide

open Finset

variable {V F E : Type} [Fintype V] [DecidableEq V]

private theorem extend (H : SimpleGraph V) (A : Finset V)
    (hi : ∀ a ∈ A, ∀ b ∈ A, ¬ H.Adj a b) :
    ∃ B : Finset V, A ⊆ B ∧ (∀ a ∈ B, ∀ b ∈ B, ¬ H.Adj a b) ∧
      ∀ a ∉ B, ∃ b ∈ B, H.Adj a b := by
  classical
  let L := univ.filter (fun B : Finset V => A ⊆ B ∧ ∀ a ∈ B, ∀ b ∈ B, ¬ H.Adj a b)
  have he (B : Finset V) : B ∈ L ↔ A ⊆ B ∧ ∀ a ∈ B, ∀ b ∈ B, ¬ H.Adj a b := by simp [L]
  obtain ⟨B,hb,hmax⟩ := exists_max_image L card ⟨A,(he _).mpr ⟨Subset.rfl,hi⟩⟩
  obtain ⟨hsub,hind⟩ := (he B).mp hb
  refine ⟨B,hsub,hind,?_⟩
  intro a ha
  by_contra hn
  have hins : insert a B ∈ L := by
    refine (he _).mpr ⟨hsub.trans (subset_insert _ _),?_⟩
    intro b hb c hc hbc
    rcases mem_insert.mp hb with eb|hb' <;> rcases mem_insert.mp hc with ec|hc'
    · exact hbc.ne (eb.trans ec.symm)
    · exact hn ⟨c,hc',eb ▸ hbc⟩
    · exact hn ⟨b,hb',ec ▸ hbc.symm⟩
    exact hind b hb' c hc' hbc
  exact (card_lt_card (ssubset_insert ha)).not_ge (hmax _ hins)

variable [Fintype F] [Fintype E] [DecidableEq E] (G : Network V F E)

theorem select (f : V → Bool)
    (hf : ∀ {a b}, (remainder (weakGraph G)).Adj a b → f a ≠ f b) :
    ∃ B : Finset V, (∀ a ∈ B, ∀ b ∈ B, ¬ (weakGraph G).Adj a b) ∧
      (∀ a ∉ B, ∃ b ∈ B, (weakGraph G).Adj a b) ∧
      ∀ a ∉ B, ∀ b ∉ B, (weakGraph G).Adj a b →
        ∃ c ∈ B, (weakGraph G).Adj a c ∧ (weakGraph G).Adj b c := by
  classical
  let R := remainder (weakGraph G)
  let A := univ.filter (fun a => f a = false ∧ ∃ d, R.Adj a d)
  have ha (a) : a ∈ A ↔ f a = false ∧ ∃ d, R.Adj a d := by simp [A]
  have hi : ∀ a ∈ A, ∀ b ∈ A, ¬ (weakGraph G).Adj a b := by
    intro a hA b hB hab
    obtain ⟨hfa,d,had⟩ := (ha a).mp hA
    apply hf (a := a) (b := b) _ (hfa.trans ((ha b).mp hB).1.symm)
    refine rem_iff.mpr ⟨hab,?_⟩
    rintro ⟨c,hac,hbc⟩
    exact isolated hab hac hbc had
  obtain ⟨B,hsub,hind,hmax⟩ := extend (weakGraph G) A hi
  refine ⟨B,hind,hmax,?_⟩
  intro a hA b hB hab
  have htri : ∃ c, (weakGraph G).Adj a c ∧ (weakGraph G).Adj b c := by
    by_contra hn
    have hr : R.Adj a b := rem_iff.mpr ⟨hab,hn⟩
    have hfa : f a ≠ false := fun h => hA (hsub ((ha a).mpr ⟨h,b,hr⟩))
    have hfb : f b ≠ false := fun h => hB (hsub ((ha b).mpr ⟨h,a,hr.symm⟩))
    exact hf hr (by cases h₁ : f a <;> cases h₂ : f b <;> first | rfl | exact (hfa h₁).elim | exact (hfb h₂).elim)
  obtain ⟨c,hac,hbc⟩ := htri
  obtain ⟨d,hd,had⟩ := hmax a hA
  rcases neighbors hab hac hbc.ne had with h|h
  · exact (hB (h ▸ hd)).elim
  exact ⟨c,h ▸ hd,hac,hbc⟩

end MAP.Weighted.WeakSide
