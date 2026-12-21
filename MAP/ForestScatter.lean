/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.ElementaryCore
public import MAP.Gallai

/-!
# Counting separated sets after projection

A separator whose vertices have unique preimages can be pulled back without
increasing its size. Each disjoint closed set hit by the projection then
requires its own component of the graph after deletion.
-/

@[expose] public section
namespace MAP.Forest

open Finset SimpleGraph
open Cslib.Combinatorics.HamiltonianAndGallai

variable {V W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]
    {J : SimpleGraph V}

/-- The component-count formulation of toughness used by suppression. -/
def Scattering (J : SimpleGraph V) : Prop :=
  ∀ S : Finset V, S.Nonempty →
    Nat.card (J.induce {v | v ∉ S}).ConnectedComponent ≤ S.card

omit [DecidableEq V] in
theorem Scattering.count (ht : Scattering J) (q : V → W)
    (A : Finset W) (D : Finset (Finset W)) (hne : A.Nonempty)
    (huniq : ∀ w ∈ A, ∃! v, q v = w)
    (hrep : ∀ K ∈ D, ∃ v, q v ∈ K)
    (hav : ∀ K ∈ D, ∀ w ∈ K, w ∉ A)
    (hdis : (↑D : Set (Finset W)).PairwiseDisjoint id)
    (hclosed : ∀ K ∈ D, ∀ u v, q u ∈ K → q v ∉ A → J.Adj u v → q v ∈ K) :
    D.card ≤ A.card := by
  let S := univ.filter fun v => q v ∈ A
  have memS (v) : v ∈ S ↔ q v ∈ A := by simp [S]
  have hs : S.Nonempty := by
    obtain ⟨w, hw⟩ := hne
    obtain ⟨v, hv, _⟩ := huniq w hw
    exact ⟨v, (memS v).mpr (hv ▸ hw)⟩
  have hcard : S.card ≤ A.card := by
    refine card_le_card_of_injOn q (fun v hv => (memS v).mp hv) ?_
    intro u hu v _ huv
    exact (huniq _ ((memS u).mp hu)).unique rfl huv.symm
  let H := J.induce {v | v ∉ S}
  choose r hr using fun K : ↥D => hrep K.val K.property
  let p : ↥D → {v // v ∉ S} :=
    fun K => ⟨r K, fun h => hav _ K.property _ (hr K) ((memS _).mp h)⟩
  let f : ↥D → H.ConnectedComponent := fun K => H.connectedComponentMk (p K)
  have hinj : Function.Injective f := by
    intro K L he
    have retain {a b : {v // v ∉ S}} (w : H.Walk a b) (ha : q a.val ∈ K.val) :
        q b.val ∈ K.val := by
      induction w with
      | nil => exact ha
      | @cons a b c hab _ ih =>
        exact ih (hclosed _ K.property _ _ ha
          (fun h => b.property ((memS _).mpr h)) (induce_adj.mp hab))
    obtain ⟨w⟩ := ConnectedComponent.exact (G := H) (v := p K) (w := p L) he
    apply Subtype.ext
    by_contra hne'
    exact disjoint_left.mp (hdis K.property L.property hne') (retain w (hr K)) (hr L)
  have hc := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hc
  exact hc.trans ((ht S hs).trans hcard)

theorem Scattering.tough (ht : Scattering J) {K : SimpleGraph V}
    [DecidableRel K.Adj] (h : J ≤ K) : Matching.Tough K := by
  intro S hs
  refine ht.count id S (inducedCompFinsets K (univ \ S)) hs
    (fun v _ => ⟨v, rfl, fun _ e => e⟩) ?_ ?_ (Gallai.pairwise_components K _) ?_
  · exact fun C hC => (mem_inducedCompFinsets_props K _ hC).nonempty
  · intro C hC v hv
    exact (mem_sdiff.mp ((mem_inducedCompFinsets_props K _ hC).subset hv)).2
  · intro C hC u v hu hv hadj
    exact (mem_inducedCompFinsets_props K _ hC).closed _ hu _
      (mem_sdiff.mpr ⟨mem_univ _, hv⟩) (h hadj)

end MAP.Forest
