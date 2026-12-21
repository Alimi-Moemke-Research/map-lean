/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.RevCountBasic
public import MAP.OddEar
import MAP.RestartMap

/-!
# Compressing a matching across a region

Retain every matched edge with an outside endpoint. Its inside endpoints
are precisely the crossing set, so an injection into the available
representatives suffices. All uncovered vertices then lie in a clique.
-/

@[expose] public section
namespace MAP.RevCompress

open Finset MAP.Matching MAP.RevCount
open Cslib.Combinatorics.HamiltonianAndGallai

variable {U : Type} [Fintype U] [DecidableEq U]
    {K H : SimpleGraph U} [DecidableRel K.Adj] [DecidableRel H.Adj]
    {S T R B : Finset U} {M : Finset (Sym2 U)} {u d : U}

/-- Complete a partial matching when its remaining vertices form a clique. -/
theorem complete_clique (hm : Matchable H S) (hst : S ⊆ T) (he : Even T.card)
    (hc : ∀ a ∈ T \ S, ∀ b ∈ T \ S, a ≠ b → H.Adj a b) : Matchable H T := by
  have hp : Even S.card := by
    obtain ⟨M,hM,hcov⟩ := hm
    rw [← hcov,matchedFinset_card_eq_two_mul hM]
    exact even_two_mul _
  have hn := (T \ S).nodup_toList
  have hchain : (T \ S).toList.IsChain H.Adj := by
    apply List.Pairwise.isChain
    exact (List.nodup_iff_pairwise_ne.mp hn).imp_of_mem
      (fun ha hb => hc _ (mem_toList.mp ha) _ (mem_toList.mp hb))
  have hlen : Even (T \ S).toList.length := by
    rw [length_toList,card_sdiff_of_subset hst,Nat.even_sub (card_le_card hst)]
    exact iff_of_true he hp
  have h := matchable_even_chain hchain hn hlen
  rw [toList_toFinset] at h
  simpa only [union_sdiff_of_subset hst] using hm.union h disjoint_sdiff

/-- Inside endpoints of retained edges are crossing endpoints.
Outside endpoints are retained unless they were the exposed vertex. -/
private theorem retained (M : Finset (Sym2 U)) (R : Finset U)
    (hcov : matchedFinset M = univ.erase u) :
    (∀ a ∈ matchedFinset (lost M Rᶜ), a ∈ R → a ∈ cross M R) ∧
    (∀ a ∉ R, a ∈ matchedFinset (lost M Rᶜ) ↔ a ≠ u) := by
  constructor
  · intro a ha hr
    obtain ⟨_,e,he,hae⟩ := mem_filter.mp ha
    obtain ⟨b,rfl⟩ := Sym2.mem_iff_exists.mp hae
    obtain ⟨hm,y,hy,hy'⟩ := mem_filter.mp he
    have hyb : y = b := (Sym2.mem_iff.mp hy').resolve_left
      (fun h => mem_compl.mp hy (h.symm ▸ hr))
    exact mem_cross.mpr ⟨hr,b,hyb ▸ mem_compl.mp hy,hm⟩
  · intro a ha
    constructor
    · intro hm
      obtain ⟨_,e,he,hae⟩ := mem_filter.mp hm
      have hh : a ∈ matchedFinset M :=
        mem_filter.mpr ⟨mem_univ _,e,(mem_filter.mp he).1,hae⟩
      rw [hcov] at hh
      exact (mem_erase.mp hh).1
    · intro h
      have hh : a ∈ matchedFinset M := by simp [hcov,h]
      obtain ⟨_,e,he,hae⟩ := mem_filter.mp hh
      exact mem_filter.mpr ⟨mem_univ _,e,
        mem_filter.mpr ⟨he,a,mem_compl.mpr ha,hae⟩,hae⟩

/-- Reroute each crossing edge to a different representative in B except d.
The matching may originally miss u instead of d if both lie in R. -/
theorem reroute (hB : B ⊆ R) (hd : d ∈ Rᶜ ∪ B) (hodd : Odd (Rᶜ ∪ B).card)
    (hc : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → H.Adj a b)
    (hadj : ∀ a b x y, K.Adj a b → x ≠ y →
      (x = a ∨ a ∈ R ∧ x ∈ R) → (y = b ∨ b ∈ R ∧ y ∈ R) → H.Adj x y)
    (hm : IsEdgeMatching K M) (hcov : matchedFinset M = univ.erase u)
    (hoff : ∀ a ∉ R, a ≠ u ↔ a ≠ d)
    (hcount : (cross M R).card ≤ (B.erase d).card) :
    Matchable H ((Rᶜ ∪ B).erase d) := by
  obtain ⟨g⟩ : Nonempty (↥(cross M R) ↪ ↥(B.erase d)) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_coe] using hcount)
  let f (a : U) := if h : a ∈ cross M R then (g ⟨a,h⟩).val else a
  let L := lost M Rᶜ
  have hl : IsEdgeMatching K L := by
    have sub : L ⊆ M := filter_subset _ _
    exact ⟨sub.trans hm.1,fun e he e' he' => hm.2 e (sub he) e' (sub he')⟩
  obtain ⟨hin,hout⟩ := retained M R hcov
  have inner (a) (ha : a ∈ matchedFinset L) (hr : a ∈ R) : f a ∈ B.erase d := by
    rw [show f a = (g ⟨a,hin a ha hr⟩).val from dite_eq_left (hin a ha hr)]
    exact (g _).property
  have outer (a) (ha : a ∉ R) : f a = a :=
    dite_eq_right (fun h => ha (mem_cross.mp h).1)
  have keep (a) (ha : a ∈ matchedFinset L) : f a ∈ R ↔ a ∈ R := by
    by_cases h : a ∈ R
    · exact iff_of_true (hB (mem_erase.mp (inner a ha h)).2) h
    · rw [outer a h]
  have hinj : Set.InjOn f (↑(matchedFinset L) : Set U) := by
    intro a ha b hb he
    have heq : a ∈ R ↔ b ∈ R := by rw [← keep a ha,he,keep b hb]
    by_cases h : a ∈ R
    · have h₁ := hin a ha h
      have h₂ := hin b hb (heq.mp h)
      simp only [f,dite_eq_left h₁,dite_eq_left h₂] at he
      exact congrArg Subtype.val (g.injective (Subtype.ext he))
    · rwa [outer a h,outer b (mt heq.mpr h)] at he
  have move (a) (ha : a ∈ matchedFinset L) : f a = a ∨ a ∈ R ∧ f a ∈ R := by
    by_cases h : a ∈ R
    · exact .inr ⟨h,(keep a ha).mpr h⟩
    · exact .inl (outer a h)
  have mapped : Matchable H ((matchedFinset L).image f) :=
    matching_on_image hl f hinj (fun a ha b hb h =>
      hadj a b _ _ h (fun he => h.ne (hinj ha hb he)) (move a ha) (move b hb))
  have sub : (matchedFinset L).image f ⊆ (Rᶜ ∪ B).erase d := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    by_cases h : a ∈ R
    · obtain ⟨hn,hb⟩ := mem_erase.mp (inner a ha h)
      exact mem_erase.mpr ⟨hn,mem_union_right _ hb⟩
    · rw [outer a h]
      exact mem_erase.mpr ⟨(hoff a h).mp ((hout a h).mp ha),mem_union_left _ (mem_compl.mpr h)⟩
  have rest (a) (ha : a ∈ (Rᶜ ∪ B).erase d \ (matchedFinset L).image f) : a ∈ R := by
    by_contra h
    have ha' := (hoff a h).mpr (mem_erase.mp (mem_sdiff.mp ha).1).1
    exact (mem_sdiff.mp ha).2 (mem_image.mpr ⟨a,(hout a h).mpr ha',outer a h⟩)
  apply complete_clique mapped sub _ (fun a ha b hb => hc a (rest a ha) b (rest b hb))
  rw [Nat.even_iff,card_erase_of_mem hd]
  rw [Nat.odd_iff] at hodd
  omega

end MAP.RevCompress
