/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.WeightedShortSide
public import MAP.WeightedSeparated
import MAP.WeightedBipartite

/-!
# Disjoint pairs that separate the special vertices

If an edge had two special endpoints, the endpoints would be unselected
weak vertices. Their common selected neighbor in the triangle contributes
a pair of labels. Hitting this pair gives one of the endpoints a selected
incident link, contradicting specialness.
-/

@[expose] public section
noncomputable section
namespace MAP.Weighted

open Finset Cslib.Multigraph WeakSide

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : Network V F E)

theorem pairs_separated (hs : HalfSafe G) (hg : ShortWeak G) :
    ∃ K : Finset (Finset E), (∀ A ∈ K, A.card = 2) ∧
      (∀ A ∈ K, ∀ B ∈ K, A ≠ B → Disjoint A B) ∧
      ∀ T : Finset E, (∀ A ∈ K, (A ∩ T).Nonempty) → Separated G T := by
  classical
  obtain ⟨f,hf⟩ := twoSides _ (rem_even hg)
  obtain ⟨B,hind,hmax,htri⟩ := WeakSide.select G f hf
  let K := (B.filter (Weak G)).image (fun v => edgeCut G.paid {v})
  have hK (A) : A ∈ K ↔ ∃ v ∈ B, Weak G v ∧ edgeCut G.paid {v} = A := by
    simp [K,and_assoc]
  refine ⟨K,?_,?_,?_⟩
  · intro A hA
    obtain ⟨v,_,hv,rfl⟩ := (hK A).mp hA
    exact hv.2
  · intro A hA D hD hn
    obtain ⟨a,ha,hwa,rfl⟩ := (hK A).mp hA
    obtain ⟨b,hb,hwb,rfl⟩ := (hK D).mp hD
    have hab : a ≠ b := fun he => hn (he ▸ rfl)
    exact disjoint_left.mpr fun _ he hf => hind _ ha _ hb (shared hwa hwb hab he hf)
  intro T ht
  have none (a : V) (ha : Special G T a) (e : E) (he : e ∈ edgeCut G.paid {a}) :
      e ∉ T := by
    rw [← (ha.weak hs).2] at he
    exact (mem_sdiff.mp he).2
  have outside (a : V) (ha : Special G T a) : a ∉ B := by
    intro hm
    obtain ⟨e,he⟩ := ht _ ((hK _).mpr ⟨a,hm,(ha.weak hs).1,rfl⟩)
    exact none a ha e (mem_inter.mp he).1 (mem_inter.mp he).2
  have sep (a b : V) (ha : Special G T a) (hb : Special G T b) (hne : a ≠ b) :
      Disjoint (covers G T {a}) (covers G T {b}) := by
    apply disjoint_left.mpr
    intro e hea heb
    have hab := shared (ha.weak hs).1 (hb.weak hs).1 hne
      (mem_sdiff.mp hea).1 (mem_sdiff.mp heb).1
    obtain ⟨c,hc,hac,hbc⟩ := htri a (outside a ha) b (outside b hb) hab
    obtain ⟨i,j,hi,hj,hpair⟩ := labels hac.symm hbc.symm hne
    obtain ⟨k,hk⟩ := ht _ ((hK _).mpr ⟨c,hc,(adj_iff.mp hac.symm).1,hpair⟩)
    obtain ⟨hmem,hT⟩ := mem_inter.mp hk
    rw [mem_insert,mem_singleton] at hmem
    rcases hmem with rfl|rfl
    · exact none a ha k (incident hac.symm.ne hi).2 hT
    exact none b hb k (incident hbc.symm.ne hj).2 hT
  refine ⟨⟨?_,?_⟩,sep⟩
  · rintro ⟨v⟩
    by_cases h : Special G T v
    · obtain ⟨b,hb,_⟩ := hmax v (outside v h)
      exact ⟨b,fun h => outside b h hb⟩
    exact ⟨v,h⟩
  intro a b c e f ha hb _ hab _ hea heb _ _
  exact (disjoint_left.mp (sep a b ha hb hab) hea heb).elim

end MAP.Weighted
