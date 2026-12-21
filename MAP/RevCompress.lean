/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.RevCompressMatching
public import MAP.RevCompressCard
public import MAP.RevLiftGraph
public import MAP.RevCount

/-!
# Compressing an arbitrary expansion at a separator

Keep the vertices outside R and any B ⊆ R of the prescribed size.
After contraction all vertices in B represent the same vertex. When a
vertex of B is deleted we can start from one fixed matching exposing
a separator representative, irrespective of which vertex was deleted.
-/

@[expose] public section
namespace MAP.RevCompress

open Finset MAP.RevCount MAP.Matching MAP.Twins MAP.RevLift
open Cslib.Combinatorics.HamiltonianAndGallai

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
    {G : SimpleGraph V} [DecidableRel G.Adj] {K : SimpleGraph U} [DecidableRel K.Adj]
    {π : U → V} {X : Finset V} {R B : Finset U} {c n : ℕ}

/-- The two crossing estimates needed for compression, with no truncation
of natural differences. The inside estimate also implies |X| + c ≤ |R|. -/
structure Crossings (K : SimpleGraph U) [DecidableRel K.Adj] (R : Finset U) (t : ℕ) : Prop where
  inside : ∃ u ∈ R, ∃ M, IsEdgeMatching K M ∧ matchedFinset M = univ.erase u ∧
    (cross M R).card + t ≤ R.card
  outside : ∀ u ∉ R, ∃ M, IsEdgeMatching K M ∧ matchedFinset M = univ.erase u ∧
    (cross M R).card + t ≤ R.card + 1

/-- The factor-critical graph after shrinking R to the representatives B. -/
theorem critical
    (hadj : ∀ a b, K.Adj a b ↔ a ≠ b ∧ (π a = π b ∨ G.Adj (π a) (π b)))
    (hR : ∀ u, u ∈ R ↔ π u ∈ X) (ht : Odd (X.card + c))
    (hcross : Crossings K R (X.card + c)) (hB : B ⊆ R)
    (hsize : B.card = R.card - X.card - c + 1) :
    IsFactorCritical ((namedGraph (Mass.contractGraph G X) (Mass.collapse X ∘ π)).induce
      (↑(Rᶜ ∪ B : Finset U) : Set U)) := by
  let p := Mass.collapse X ∘ π
  let H := namedGraph (Mass.contractGraph G X) p
  have none_of_mem (a) (ha : a ∈ R) : p a = none := by
    simp [p,Mass.collapse,(hR a).mp ha]
  have clique (a) (ha : a ∈ R) (b) (hb : b ∈ R) (hne : a ≠ b) : H.Adj a b :=
    ⟨hne,.inl ((none_of_mem a ha).trans (none_of_mem b hb).symm)⟩
  have same {a x} (h : x = a ∨ a ∈ R ∧ x ∈ R) : p x = p a := by
    rcases h with rfl | ⟨ha,hx⟩
    · rfl
    · rw [none_of_mem a ha,none_of_mem x hx]
  have preserve (a b x y) (hab : K.Adj a b) (hne : x ≠ y)
      (hx : x = a ∨ a ∈ R ∧ x ∈ R) (hy : y = b ∨ b ∈ R ∧ y ∈ R) : H.Adj x y := by
    refine ⟨hne,?_⟩
    rw [same hx,same hy]
    by_cases h : p a = p b
    · exact .inl h
    · have hne' : π a ≠ π b := fun he => h (congrArg (Mass.collapse X) he)
      exact .inr (adj_collapse X (((hadj _ _).mp hab).2.resolve_left hne') h)
  obtain ⟨u,hu,M,hm,hcov,hcnt⟩ := hcross.inside
  have hd : Disjoint Rᶜ B := disjoint_left.mpr fun _ hr hb => mem_compl.mp hr (hB hb)
  have ho : Odd (Rᶜ ∪ B).card := by
    have h := matchedFinset_card_eq_two_mul hm
    rw [hcov] at h
    have he := card_erase_add_one (mem_univ u)
    rw [card_univ] at he
    have := card_compl_add_card R
    rw [Nat.odd_iff,card_union_of_disjoint hd]
    rw [Nat.odd_iff] at ht
    omega
  have hne : B.Nonempty := card_pos.mp (by omega)
  refine (factorCritical_induce_iff H _).mpr ⟨hne.mono subset_union_right,?_⟩
  intro d hdel
  by_cases h : d ∈ R
  · have hb := (mem_union.mp hdel).resolve_left (fun hn => mem_compl.mp hn h)
    refine reroute hB hdel ho clique preserve hm hcov ?_ ?_
    · intro a ha
      exact iff_of_true (fun he => ha (he.symm ▸ hu)) (fun he => ha (he.symm ▸ h))
    · rw [card_erase_of_mem hb]
      omega
  · obtain ⟨N,hn,hN,hc⟩ := hcross.outside d h
    refine reroute hB hdel ho clique preserve hn hN (fun _ _ => Iff.rfl) ?_
    rw [erase_eq_of_notMem (fun hb => h (hB hb))]
    omega

/-- Keep every outside representative and exactly |R| - |X| - c + 1
copies of the contracted vertex. The number of extra copies drops by c. -/
theorem compress (hsur : Function.Surjective π)
    (hadj : ∀ a b, K.Adj a b ↔ a ≠ b ∧ (π a = π b ∨ G.Adj (π a) (π b)))
    (hR : ∀ u, u ∈ R ↔ π u ∈ X) (ht : Odd (X.card + c))
    (hcross : Crossings K R (X.card + c)) (hsize : Fintype.card U ≤ Fintype.card V + n) :
    c ≤ n ∧ Expandable (Mass.contractGraph G X) univ (n - c) := by
  obtain ⟨u,hu,M,_,_,hcnt⟩ := hcross.inside
  have hmin : X.card + c ≤ R.card := by omega
  obtain ⟨hcost,hbound⟩ := compress_card hsur hR hsize hmin
  obtain ⟨B,hB,hb⟩ := exists_subset_card_eq
    (show R.card - X.card - c + 1 ≤ R.card by have := Nat.odd_iff.mp ht; omega)
  let D := Rᶜ ∪ B
  let p := Mass.collapse X ∘ π
  let H := (namedGraph (Mass.contractGraph G X) p).induce (↑D : Set U)
  let q : ↥D → Mass.Quotient X := fun a => p a.val
  have hc : IsFactorCritical H := critical hadj hR ht hcross hB hb
  refine ⟨hcost,↥D,inferInstance,inferInstance,H,inferInstance,q,hc,?_,?_,?_⟩
  · apply eq_univ_of_forall
    rintro (_ | ⟨v,hv⟩)
    · obtain ⟨a,ha⟩ := card_pos.mp (show 0 < B.card by omega)
      exact mem_image.mpr ⟨⟨a,mem_union_right _ ha⟩,mem_univ _,by
        simp [q,p,Mass.collapse,(hR a).mp (hB ha)]⟩
    · obtain ⟨a,rfl⟩ := hsur v
      have ha := mem_compl.mpr (mt (hR a).mp hv)
      exact mem_image.mpr ⟨⟨a,mem_union_left _ ha⟩,mem_univ _,by
        simp [q,p,Mass.collapse,hv]⟩
  · intro a b
    exact and_congr_left' (not_congr Subtype.val_inj)
  · have hd : Disjoint Rᶜ B := disjoint_left.mpr fun _ hr hb => mem_compl.mp hr (hB hb)
    rw [Fintype.card_coe,card_univ]
    unfold D
    rwa [card_union_of_disjoint hd,hb]

end MAP.RevCompress

namespace MAP.Twins.Piece

open Finset MAP.RevCount MAP.Matching
open Cslib.Combinatorics.HamiltonianAndGallai

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Every expansion budget pays for this piece and leaves enough for its
contraction. This includes the case where the piece fills the graph. -/
theorem compress (P : Piece G) {n : ℕ} (h : Expandable G univ n) :
    P.cost ≤ n ∧ Expandable (Mass.contractGraph G P.X) univ (n - P.cost) := by
  obtain ⟨U,finU,decU,K,decK,π,hk,hπ,hg,hs⟩ := h
  have sur : Function.Surjective π := by
    intro v
    obtain ⟨u,_,hu⟩ := mem_image.mp (show v ∈ univ.image π by rw [hπ]; exact mem_univ _)
    exact ⟨u,hu⟩
  rw [card_univ] at hs
  have del := ((factorCritical_iff K).mp hk).2
  refine RevCompress.compress sur hg (fun _ => mem_reps) P.odd_cost ?_ hs
  constructor
  · obtain ⟨v,hv⟩ := P.minimal.nonempty
    obtain ⟨u,rfl⟩ := sur v
    obtain ⟨M,hm,hcov⟩ := del u
    refine ⟨u,mem_reps.mpr (mem_union_left _ hv),M,hm,hcov,?_⟩
    rw [← Nat.add_assoc]
    exact in_F P π sur hg hm hcov hv
  · intro u hu
    obtain ⟨M,hm,hcov⟩ := del u
    refine ⟨M,hm,hcov,?_⟩
    rw [← Nat.add_assoc]
    exact outside P π sur hg hm hcov (mt mem_reps.mpr hu)

end MAP.Twins.Piece
