/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Charge

/-!
# An alternating component through a prescribed exit

Reserve the prescribed endpoints in the confined family. Closing that
edge under the old and new matchings gives an alternating component.
If the old exit of the same odd component lay outside, splicing the two
matchings would assign two separator vertices to this odd component.
-/

@[expose] public section
namespace MAP.Flexibility

open Finset MAP.Separator MAP.Matching
open Cslib.Combinatorics.HamiltonianAndGallai

variable {V : Type*} [Fintype V] [DecidableEq V]
    {J : SimpleGraph V} [DecidableRel J.Adj] {M N P : Finset (Sym2 V)}
    {r b u v w : V} {D : Finset (Finset V)} {B K T W : Finset V}

private def within (M : Finset (Sym2 V)) (T : Finset V) : Finset (Sym2 V) :=
  M.filter fun e => ∀ x ∈ e, x ∈ T

omit [DecidableRel J.Adj] in
private theorem within_mem (h : ∀ p ∈ T, ∀ q, s(p,q) ∈ M → q ∈ T)
    (hu : u ∈ T) (he : s(u,v) ∈ M) : s(u,v) ∈ within M T := by
  refine mem_filter.mpr ⟨he,?_⟩
  intro x hx
  rcases Sym2.mem_iff.mp hx with rfl | rfl
  · exact hu
  · exact h _ hu _ he

omit [DecidableRel J.Adj] in
private theorem within_cover (h : ∀ p ∈ T, ∀ q, s(p,q) ∈ M → q ∈ T) :
    matchedFinset (within M T) = matchedFinset M ∩ T := by
  ext p
  constructor
  · intro hp
    obtain ⟨_,e,he,hpe⟩ := mem_filter.mp hp
    obtain ⟨he',ht⟩ := mem_filter.mp he
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,e,he',hpe⟩,ht _ hpe⟩
  · intro hp
    obtain ⟨hm,ht⟩ := mem_inter.mp hp
    obtain ⟨_,e,he,hpe⟩ := mem_filter.mp hm
    obtain ⟨q,rfl⟩ := Sym2.mem_iff_exists.mp hpe
    exact mem_filter.mpr ⟨mem_univ _,_,within_mem h ht he,Sym2.mem_mk_left ..⟩

/-- Take the component containing the prescribed edge, then restrict
the replacement matching to that component. -/
private theorem alternating_piece (hP : IsEdgeMatching J P) (hcov : matchedFinset P = W)
    (hclosed : ∀ a ∈ W, ∀ c, s(a,c) ∈ M → c ∈ W) (hwv : s(w,v) ∈ P) :
    ∃ T : Finset V, ∃ N : Finset (Sym2 V), w ∈ T ∧ T ⊆ W ∧
      (∀ a ∈ T, ∀ c, s(a,c) ∈ M → c ∈ T) ∧ IsEdgeMatching J N ∧
      matchedFinset N = T ∧ s(w,v) ∈ N ∧
      (∀ R : V → Prop, (∀ a ∈ T, ∀ c, s(a,c) ∈ M ∨ s(a,c) ∈ N → (R a ↔ R c)) →
        ∀ a ∈ T, ∀ c ∈ T, R a ↔ R c) := by
  classical
  let step (a c : V) := s(a,c) ∈ M ∨ s(a,c) ∈ P
  let T := univ.filter fun a => Relation.ReflTransGen step w a
  have mem {a : V} : a ∈ T ↔ Relation.ReflTransGen step w a := by simp [T]
  have hw : w ∈ T := mem.mpr .refl
  have hop {a c} (ha : a ∈ T) (h : step a c) : c ∈ T := mem.mpr ((mem.mp ha).tail h)
  have old : ∀ a ∈ T, ∀ c, s(a,c) ∈ M → c ∈ T := fun _ ha _ h => hop ha (.inl h)
  have new : ∀ a ∈ T, ∀ c, s(a,c) ∈ P → c ∈ T := fun _ ha _ h => hop ha (.inr h)
  have hsub : T ⊆ W := by
    intro a ha
    have hr := mem.mp ha
    clear ha
    induction hr with
    | refl =>
      rw [← hcov]
      exact mem_filter.mpr ⟨mem_univ _,_,hwv,Sym2.mem_mk_left ..⟩
    | tail _ he ih =>
      rcases he with he | he
      · exact hclosed _ ih _ he
      · rw [← hcov]
        exact mem_filter.mpr ⟨mem_univ _,_,he,Sym2.mem_mk_right ..⟩
  refine ⟨T,within P T,hw,hsub,old,edgeMatching_subset hP (filter_subset _ _),
    by rw [within_cover new,hcov,inter_eq_right.mpr hsub],within_mem new hw hwv,?_⟩
  intro R hR
  have hconst (a : V) (ha : a ∈ T) : R w ↔ R a := by
    have hr := mem.mp ha
    clear ha
    induction hr with
    | refl => exact Iff.rfl
    | tail h he ih =>
      have ht := mem.mpr h
      exact ih.trans (hR _ ht _ (Or.imp_right (within_mem new ht) he))
  exact fun a ha c hc => (hconst a ha).symm.trans (hconst c hc)

/-- Exchange a component for an internal perfect matching while keeping
the old matching, including any prescribed edge, on the outside. -/
private theorem complete_matching (hM : IsEdgeMatching J M) (hone : 2 * M.card + 1 = Fintype.card V)
    (hr : r ∉ matchedFinset M) (hrt : r ∉ T)
    (hclosed : ∀ a ∈ T, ∀ c, s(a,c) ∈ M → c ∈ T)
    (hN : IsEdgeMatching J N) (hn : matchedFinset N = T) :
    ∃ Q, IsEdgeMatching J Q ∧ matchedFinset Q = univ.erase r ∧ N ⊆ Q ∧ (∀ b ∉ T, ∀ u, s(b,u) ∈ M → s(b,u) ∈ Q) := by
  have hc : ∀ p ∈ Tᶜ, ∀ q, s(p,q) ∈ M → q ∈ Tᶜ := by
    intro p hp q he
    exact mem_compl.mpr (fun h => mem_compl.mp hp (hclosed _ h _ (by rwa [Sym2.eq_swap])))
  have hd : Disjoint (matchedFinset (within M Tᶜ)) (matchedFinset N) := by
    rw [within_cover hc,hn]
    exact disjoint_left.mpr fun _ h => mem_compl.mp (mem_inter.mp h).2
  refine ⟨within M Tᶜ ∪ N,matching_union (edgeMatching_subset hM (filter_subset _ _)) hN hd,
    ?_,subset_union_right,fun _ hb _ hbu => mem_union_left _ (within_mem hc (mem_compl.mpr hb) hbu)⟩
  rw [covered_union,within_cover hc,hn,covered_erase hM hone hr]
  ext a
  simp only [mem_union,mem_inter,mem_compl,mem_erase,mem_univ,and_true]
  grind

namespace ChargeSet

variable (hc : ChargeSet J M r D B)
include hc

/-- A matching missing only the root cannot use two different exits
from a confined component. -/
private theorem unique_exit (hK : K ∈ confined D (neighborhood J) B)
    (hb : b ∈ B) (hw : w ∈ B) (hu : u ∈ K) (hv : v ∈ K)
    {Q : Finset (Sym2 V)} (hQ : IsEdgeMatching J Q) (hcov : matchedFinset Q = univ.erase r)
    (hbu : s(b,u) ∈ Q) (hwv : s(w,v) ∈ Q) : b = w := by
  let H := confined D (neighborhood J) B
  have hh : H ⊆ inducedCompFinsets J (gallaiD J) := (filter_subset _ _).trans hc.components
  have ha (L) (hL : L ∈ H) : r ∉ L := hc.avoids L (mem_filter.mp hL).1
  have hone := card_erase_add_one (mem_univ r)
  rw [← hcov,matchedFinset_card_eq_two_mul hQ,card_univ] at hone
  obtain ⟨_,⟨f,hf⟩,_⟩ := gallai_confined_assignment hQ hone (show r ∉ matchedFinset Q by
    rw [hcov]; exact notMem_erase _ _) hh ha hc.minimal.large confined_exits
  have eq (a : ↥B) {z : V} (hz : z ∈ K) (haz : s(a.val,z) ∈ Q) :
      f a = ⟨K,hK⟩ := by
    obtain ⟨y,hy,hay⟩ := hf a
    have he := edgeMatching_eq_of_mk_mem hQ hay haz
    apply Subtype.ext
    by_contra hn
    have hd := Gallai.pairwise_components J (gallaiD J) (hh (f a).property) (hh hK) hn
    exact disjoint_left.mp hd hy (he.symm ▸ hz)
  exact congrArg Subtype.val
    (f.injective ((eq ⟨b,hb⟩ hu hbu).trans (eq ⟨w,hw⟩ hv hwv).symm))

/-- The component containing a prescribed new exit also contains the old
separator vertex, for any matching that misses only the root. -/
theorem old_exit (hM : IsEdgeMatching J M) (hone : 2 * M.card + 1 = Fintype.card V)
    (hr : r ∉ matchedFinset M) (hK : K ∈ confined D (neighborhood J) B)
    (hb : b ∈ B) (hwB : w ∈ B) (hu : u ∈ K) (hv : v ∈ K)
    (hbu : s(b,u) ∈ M) (hwT : w ∈ T) (hrT : r ∉ T)
    (hclosed : ∀ a ∈ T, ∀ c, s(a,c) ∈ M → c ∈ T)
    (hN : IsEdgeMatching J N) (hn : matchedFinset N = T) (hwv : s(w,v) ∈ N) :
    b ∈ T := by
  by_contra hbT
  obtain ⟨Q,hQ,hq,hnq,hout⟩ := complete_matching hM hone hr hrT hclosed hN hn
  have hbw := hc.unique_exit hK hb hwB hu hv hQ hq (hout _ hbT _ hbu) (hnq hwv)
  exact hbT (hbw.symm ▸ hwT)

/-- The alternating component containing the new exit also contains the
old separator vertex b. Its vertex set consists of whole old pairs. -/
theorem confined_cycle (hM : IsEdgeMatching J M) (hone : 2 * M.card + 1 = Fintype.card V)
    (hr : r ∉ matchedFinset M) (hK : K ∈ confined D (neighborhood J) B)
    (hb : b ∈ B) (hu : u ∈ K) (hbu : s(b,u) ∈ M)
    (hv : v ∈ K) (hw : w ∉ K) (hadj : J.Adj w v) :
    ∃ T : Finset V, ∃ N : Finset (Sym2 V), b ∈ T ∧ r ∉ T ∧
      (∀ p ∈ T, ∀ q, s(p,q) ∈ M → q ∈ T) ∧ IsEdgeMatching J N ∧
      matchedFinset N = T ∧ s(w,v) ∈ N ∧
      (∀ R : V → Prop, (∀ a ∈ T, ∀ c, s(a,c) ∈ M ∨ s(a,c) ∈ N → (R a ↔ R c)) →
        ∀ a ∈ T, ∀ c ∈ T, R a ↔ R c) := by
  let W := B ∪ (confined D (neighborhood J) B).biUnion id
  have hwB : w ∈ B := confined_exits K hK v hv w hadj.symm hw
  have hwW : w ∈ W := mem_union_left _ hwB
  have hvW : v ∈ W := mem_union_right _ (mem_biUnion.mpr ⟨K,hK,hv⟩)
  obtain ⟨P,hP,hcov⟩ := expose_inside hc.components hc.separator hc.minimal hc.tight hK hv hwB
  change matchedFinset P = W \ {w,v} at hcov
  have hnew := (add_prescribed hadj hP (by rw [hcov]; simp) (by rw [hcov]; simp)).1
  have he : matchedFinset (insert s(w,v) P) = W := by
    have hs : matchedFinset ({s(w,v)} : Finset (Sym2 V)) = {w,v} := by
      ext z
      simp [matchedFinset,Sym2.mem_iff]
    rw [← singleton_union,covered_union,hs,hcov,union_sdiff_of_subset]
    exact insert_subset hwW (singleton_subset_iff.mpr hvW)
  obtain ⟨T,N,hwT,ht,hclosed,hN,hn,hwv,hconn⟩ :=
    alternating_piece hnew he hc.closed (mem_insert_self _ _)
  have hrT : r ∉ T := fun h => hc.root_outside hr (ht h)
  refine ⟨T,N,?_,hrT,hclosed,hN,hn,hwv,hconn⟩
  exact hc.old_exit hM hone hr hK hb hwB hu hv hbu hwT hrT hclosed hN hn hwv

/-- A maximum matching with the chosen exit can be sought in the entire
graph with the root removed. The algorithm need not encode the confined set. -/
theorem prescribed_exists (hM : IsEdgeMatching J M) (hone : 2 * M.card + 1 = Fintype.card V)
    (hr : r ∉ matchedFinset M) (hK : K ∈ confined D (neighborhood J) B)
    (hb : b ∈ B) (hu : u ∈ K) (hbu : s(b,u) ∈ M)
    (hv : v ∈ K) (hw : w ∉ K) (hadj : J.Adj w v) :
    ∃ Q, IsEdgeMatching J Q ∧ matchedFinset Q = univ.erase r ∧ s(w,v) ∈ Q := by
  obtain ⟨_,_,_,hrT,hclosed,hN,hn,hwv,_⟩ :=
    hc.confined_cycle hM hone hr hK hb hu hbu hv hw hadj
  obtain ⟨Q,hQ,hq,hnq,_⟩ := complete_matching hM hone hr hrT hclosed hN hn
  exact ⟨Q,hQ,hq,hnq hwv⟩

end ChargeSet

end MAP.Flexibility
