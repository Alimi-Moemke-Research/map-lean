/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.BridgeRows
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# An integral skeleton bounds the rank of the residual cut rows

The map π gives names to components of the fixed graph. Only one
property is needed. Vertices with equal names are never separated by
a cut missing every fixed label. The root orients these cuts, and the
laminar count applies after projection to their component names.
-/

@[expose] public section
noncomputable section
namespace MAP.BridgeRank

open Finset MAP.TightRows Cslib.Multigraph Cslib.WeightedCut Submodule

variable {V F E C : Type} [Fintype V] [Fintype F] [Fintype E] [DecidableEq V]
  [DecidableEq E] {G : Network V F E} {J A : Finset E} {x : E → ℝ} {r : V}
  [Fintype C] (π : V → C)

def Respects (G : Network V F E) (J : Finset E) (π : V → C) : Prop :=
  ∀ S, fixed G J S = ∅ → ∀ u v, π u = π v → u ∈ S → v ∈ S

private theorem projected_count (hπ : Respects G J π)
    {L : Finset (Finset V)} (hl : Laminar.IsLaminar L)
    (hL : ∀ S ∈ L, fixed G J S = ∅ ∧ S.Nonempty ∧ r ∉ S) :
    L.card ≤ 2 * Fintype.card C - 3 := by
  classical
  let p := fun S : Finset V => S.image π
  have inv {S : Finset V} (hs : S ∈ L) {u : V} (hu : π u ∈ p S) : u ∈ S := by
    obtain ⟨v,hv,he⟩ := mem_image.mp hu
    exact hπ S (hL S hs).1 _ _ he hv
  have inj : (L.image p).card = L.card := by
    apply card_image_iff.mpr
    intro S hS T hT he
    exact Subset.antisymm
      (fun u hu => inv hT (he ▸ (show π u ∈ p S from mem_image_of_mem π hu)))
      (fun u hu => inv hS (he.symm ▸ (show π u ∈ p T from mem_image_of_mem π hu)))
  have hlam : Laminar.IsLaminar (L.image p) := by
    intro U hu W hw
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hu
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hw
    rcases hl _ hS _ hT with hd|h|h
    · left
      apply disjoint_left.mpr
      intro c hc hd'
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hc
      exact disjoint_left.mp hd hv (inv hT hd')
    · exact .inr (.inl (image_mono π h))
    · exact .inr (.inr (image_mono π h))
  have hs : ∀ U ∈ L.image p, U ⊆ univ.erase (π r) := by
    intro U hu
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hu
    intro v hv
    exact mem_erase.mpr ⟨fun h => (hL S hS).2.2 (inv hS (h ▸ hv)),mem_univ _⟩
  have hn : ∀ U ∈ L.image p, U.Nonempty := by
    intro U hu
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hu
    exact (hL S hS).2.1.image π
  have h := Laminar.card_bound hlam hs hn
  rw [inj,card_erase_of_mem (mem_univ _),card_univ] at h
  omega

private theorem small_generators (hπ : Respects G J π) (hx : ∀ e, 0 ≤ x e)
    (hs : G.CutBounds x) (hj : ∀ e ∈ J, x e = 1) (hp : ∀ e ∈ A, 0 < residual J x e)
    (r : V) :
    ∃ B : Finset (Finset V),
      B.card ≤ (bridges G J).card + (2 * Fintype.card C - 3) ∧
      ∀ S ∈ oriented G x 2 r,
        (row G S ∘ (Subtype.val : ↥A → E)) ∈
          span ℝ ((fun T => row G T ∘ (Subtype.val : ↥A → E)) '' (↑B : Set (Finset V))) := by
  classical
  let R (S : Finset V) := row G S ∘ (Subtype.val : ↥A → E)
  let T := (oriented G x 2 r).filter (fun S => fixed G J S = ∅)
  have hpos : ∀ e : ↥A, 0 < x e.val := by
    intro e
    have h := hp e.val e.property
    unfold residual at h
    split at h
    · exact (lt_irrefl _ h).elim
    · exact h
  obtain ⟨L,hL,hl,_,hspan⟩ := Laminar.exists_spanning (T := T) (row := R) (by
    intro S hS U hU hsu _ _
    obtain ⟨hS',hsf⟩ := mem_filter.mp hS
    obtain ⟨hU',huf⟩ := mem_filter.mp hU
    obtain ⟨hu,hv,hw⟩ := uncross_on hx ((safe_two G x).mpr hs) r
      (Subtype.val : ↥A → E) hpos S hS' U hU' hsu
    obtain ⟨hf,hg⟩ := fixed_uncross G J hsf huf
    exact ⟨mem_filter.mpr ⟨hu,hf⟩,mem_filter.mpr ⟨hv,hg⟩,hw⟩)
  have hcount := projected_count π hπ (r := r) hl (by
    intro S hS
    obtain ⟨h,hf⟩ := mem_filter.mp (hL hS)
    obtain ⟨ht,hr⟩ := (mem_oriented G x 2).mp h
    exact ⟨hf,ht.1.1,hr⟩)
  let P (i : F ⊕ E) (S : Finset V) := S ∈ oriented G x 2 r ∧ fixed G J S = {i}
  have sel (i : F ⊕ E) : ∃ U, (∃ S, P i S) → P i U := by
    by_cases h : ∃ S, P i S
    · obtain ⟨S,hs⟩ := h
      exact ⟨S,fun _ => hs⟩
    · exact ⟨∅,fun he => (h he).elim⟩
  choose pick hpick using sel
  let B := (bridges G J).image pick ∪ L
  let W := span ℝ (R '' (↑B : Set (Finset V)))
  have hzero (S : Finset V) (ht : S ∈ T) : R S ∈ W := by
    have hz : R S ∈ span ℝ (R '' (↑L : Set (Finset V))) := by
      rw [hspan]
      exact subset_span (Set.mem_image_of_mem R ht)
    exact (span_mono (Set.image_mono (show (↑L : Set (Finset V)) ⊆ ↑B from
      fun _ h => mem_union_right _ h))) hz
  refine ⟨B,(card_union_le _ _).trans (Nat.add_le_add card_image_le hcount),?_⟩
  intro S hS
  change R S ∈ W
  by_cases h2 : 2 ≤ (fixed G J S).card
  · have hh := row_zero hx hj ((mem_oriented G x 2).mp hS).1 h2 hp
    unfold R
    rw [hh]
    exact W.zero_mem
  by_cases hz : fixed G J S = ∅
  · exact hzero _ (mem_filter.mpr ⟨hS,hz⟩)
  have h1 : (fixed G J S).card = 1 := by
    have := card_pos.mpr (ne_empty_iff_nonempty.mp hz)
    omega
  obtain ⟨i,hi⟩ := card_eq_one.mp h1
  obtain ⟨hu,hf⟩ := hpick i ⟨S,hS,hi⟩
  have hrow : R (pick i) ∈ W :=
    subset_span (Set.mem_image_of_mem R (show pick i ∈ B from mem_union_left _
      (mem_image_of_mem pick ((mem_bridges G J).mpr ⟨S,hi⟩))))
  by_cases he : S = pick i
  · exact he.symm ▸ hrow
  obtain ⟨hT,hr⟩ := same_bridge hx hs hj hS hu he (hi.trans hf.symm) h1 hp
  have hsum : R S + R (pick i) ∈ W := hr.symm ▸ hzero _ (mem_filter.mpr hT)
  simpa only [add_sub_cancel_right] using W.sub_mem hsum hrow

/-- Lemma F.3 for a laminar basis on the positive residual labels. -/
theorem rank_bound (hπ : Respects G J π) (hx : ∀ e, 0 ≤ x e)
    (hs : G.CutBounds x) (hj : ∀ e ∈ J, x e = 1) (hp : ∀ e ∈ A, 0 < residual J x e)
    (hb : HasBasis G x 2 r A) :
    A.card ≤ (bridges G J).card + (2 * Fintype.card C - 3) := by
  classical
  obtain ⟨B,hcount,hmem⟩ := small_generators π hπ hx hs hj hp r
  let R (S : Finset V) := row G S ∘ (Subtype.val : ↥A → E)
  obtain ⟨L,hL,_,hi,hc⟩ := hb
  have hle : span ℝ (Set.range fun i : ↥L => R i.val) ≤
      span ℝ (↑(B.image R) : Set (↥A → ℝ)) := by
    rw [coe_image]
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hmem _ (hL i.property)
  have he : Fintype.card ↥L = Module.finrank ℝ
      (span ℝ (Set.range fun i : ↥L => R i.val)) :=
    linearIndependent_iff_card_eq_finrank_span.mp hi
  rw [Fintype.card_coe,hc] at he
  rw [he]
  exact (finrank_mono hle).trans
    ((finrank_span_finset_le_card _).trans (card_image_le.trans hcount))

end MAP.BridgeRank
