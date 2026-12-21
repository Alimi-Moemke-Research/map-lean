/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.RevCountBasic
public import MAP.Recursion

/-!
# Crossing bounds for a piece of the true-twin recursion

Select one representative of each original vertex in the confined
components. Each selected component is odd. A matching covering them
must use one more representative per component, either of the separator
or of a vertex in that very component. These additional representatives
are distinct and none is available to match outside the piece.
-/

@[expose] public section
namespace MAP.RevCount

open Finset MAP.Twins MAP.Matching Cslib.Combinatorics.HamiltonianAndGallai

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
    {G : SimpleGraph V} [DecidableRel G.Adj] {K : SimpleGraph U} [DecidableRel K.Adj]
    (P : Twins.Piece G) (π : U → V) (sur : Function.Surjective π)
    (adj : ∀ a b, K.Adj a b ↔ a ≠ b ∧ (π a = π b ∨ G.Adj (π a) (π b)))
    {M : Finset (Sym2 U)} {x : U}

private theorem piece_odd {L : Finset V} (hL : L ∈ P.H) : Odd L.card := by
  obtain ⟨v,hv⟩ := P.H_nonempty L hL
  obtain ⟨N,hn,hc⟩ := P.critical L (P.H_subset hL) v hv
  have he := matchedFinset_card_eq_two_mul hn
  rw [hc] at he
  exact ⟨N.card,by rw [← he,card_erase_add_one hv]⟩

private theorem piece_disjoint : Disjoint P.F (P.H.biUnion id) :=
  (disjoint_biUnion_right ..).mpr P.H_disjoint

omit [DecidableRel K.Adj] in
include adj in
/-- A neighbor outside the selection in L either represents another
vertex of the separator or is an unselected representative in L. -/
private theorem selected_exits {s : V → U} (hs : Function.LeftInverse π s)
    {L : Finset V} (hL : L ∈ P.H) :
    ∀ v ∈ L.image s, ∀ w, K.Adj v w → w ∉ L.image s →
      w ∈ reps π P.X \ (P.H.biUnion id).image s := by
  intro v hv w hvw hw
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
  have ha := ((adj _ _).mp hvw).2
  rw [hs u] at ha
  by_cases h : π w ∈ L
  · refine mem_sdiff.mpr ⟨mem_reps.mpr
      (mem_union_right _ (mem_biUnion.mpr ⟨L,hL,h⟩)),?_⟩
    intro he
    obtain ⟨z,_,rfl⟩ := mem_image.mp he
    rw [hs z] at h
    exact hw (mem_image_of_mem s h)
  · have hf := P.H_exits L hL u hu (π w)
      (ha.resolve_left (fun e => h (e ▸ hu))) h
    refine mem_sdiff.mpr ⟨mem_reps.mpr (mem_union_left _ hf),?_⟩
    intro he
    obtain ⟨z,hz,rfl⟩ := mem_image.mp he
    rw [hs z] at hf
    exact disjoint_left.mp (piece_disjoint P) hf hz

private theorem covered_ne {v w : U} (hc : matchedFinset M = univ.erase x)
    (h : s(v,w) ∈ M) : v ≠ x := by
  have hv : v ∈ matchedFinset M := mem_filter.mpr ⟨mem_univ _,_,h,Sym2.mem_mk_left ..⟩
  rw [hc] at hv
  exact (mem_erase.mp hv).1

include sur adj in
/-- In the remaining part of R, each confined component accounts for
its original cardinality plus one, disjointly from the crossing edges. -/
theorem crossing_bound (hm : IsEdgeMatching K M) (hc : matchedFinset M = univ.erase x)
    (hx : π x ∉ P.H.biUnion id) :
    (cross M (reps π P.X)).card + P.X.card + P.cost ≤
      ((reps π P.X).erase x).card + 1 := by
  let R := reps π P.X
  let C := cross M R
  let s := Function.surjInv sur
  have hs : Function.LeftInverse π s := Function.surjInv_eq sur
  let T := (P.H.biUnion id).image s
  have hT : T ⊆ R.erase x := by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    have hu' : π (s u) ∈ P.H.biUnion id := by rwa [hs u]
    exact mem_erase.mpr ⟨fun e => hx (e ▸ hu'),mem_reps.mpr (mem_union_right _ hu')⟩
  have hL (L : Finset V) (h : L ∈ P.H) : L.image s ⊆ T :=
    image_subset_image fun _ hv => mem_biUnion.mpr ⟨L,h,hv⟩
  have hC : C ⊆ R.erase x \ T := by
    intro v hv
    obtain ⟨hvR,w,hw,hvw⟩ := mem_cross.mp hv
    refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨covered_ne hc hvw,hvR⟩,?_⟩
    intro hvT
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hvT
    obtain ⟨L,h,hul⟩ := mem_biUnion.mp hu
    have exit := selected_exits P π adj hs h (s u) (mem_image_of_mem s hul) w
      (K.mem_edgeFinset.mp (hm.1 hvw))
      (fun hw' => hw ((mem_erase.mp (hT (hL L h hw'))).2))
    exact hw (mem_sdiff.mp exit).1
  let B := (R.erase x \ T) \ C
  have ex (L : ↥P.H) : ∃ w : ↥B, ∃ v ∈ L.val.image s, s(w.val,v) ∈ M := by
    have ho : Odd (L.val.image s).card := by
      rw [card_image_of_injective _ hs.injective]
      exact piece_odd P L.property
    obtain ⟨w,hw⟩ := witness_of_odd hm ho (selected_exits P π adj hs L.property)
    rcases hw with ⟨hw,v,hv,hmatch⟩ | ⟨hw,hmiss⟩
    · obtain ⟨hwR,hwT⟩ := mem_sdiff.mp hw
      have hwC : w ∉ C := by
        intro he
        obtain ⟨_,u,hu,he'⟩ := mem_cross.mp he
        have hvR := (mem_erase.mp (hT (hL L.val L.property hv))).2
        exact hu (edgeMatching_eq_of_mk_mem hm hmatch he' ▸ hvR)
      exact ⟨⟨w,mem_sdiff.mpr ⟨mem_sdiff.mpr
        ⟨mem_erase.mpr ⟨covered_ne hc hmatch,hwR⟩,hwT⟩,hwC⟩⟩,v,hv,hmatch⟩
    · rw [hc] at hmiss
      exact False.elim (hmiss (mem_erase.mpr
        ⟨(mem_erase.mp (hT (hL L.val L.property hw))).1,mem_univ _⟩))
  choose f hf using ex
  have inj : Function.Injective f := by
    intro L L' e
    obtain ⟨v,hv,hv'⟩ := hf L
    obtain ⟨w,hw,hw'⟩ := hf L'
    rw [e] at hv'
    obtain rfl := edgeMatching_eq_of_mk_mem hm hv' hw'
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    obtain ⟨b,hb,hab⟩ := mem_image.mp hw
    obtain rfl := hs.injective hab
    apply Subtype.ext
    by_contra hne
    exact disjoint_left.mp (P.H_pairwise L.property L'.property hne) ha hb
  have hB : P.H.card ≤ B.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f inj
  have hb : B.card + C.card = (R.erase x \ T).card := card_sdiff_add_card_eq_card hC
  have ht := card_sdiff_add_card_eq_card hT
  have hsize : T.card = (P.H.biUnion id).card := card_image_of_injective _ hs.injective
  have hX : P.X.card = P.F.card + (P.H.biUnion id).card :=
    card_union_of_disjoint (piece_disjoint P)
  have hF : P.F.card ≤ P.H.card := P.minimal.large
  change C.card + P.X.card + (P.H.card - P.F.card + 1) ≤ (R.erase x).card + 1
  omega

include sur adj in
/-- Deleting a representative of F consumes one place in the piece. -/
theorem in_F (hm : IsEdgeMatching K M) (hc : matchedFinset M = univ.erase x)
    (hx : π x ∈ P.F) :
    (cross M (reps π P.X)).card + P.X.card + P.cost ≤ (reps π P.X).card := by
  have h := crossing_bound P π sur adj hm hc (disjoint_left.mp (piece_disjoint P) hx)
  rwa [card_erase_add_one (mem_reps.mpr (mem_union_left _ hx) : x ∈ reps π P.X)] at h

include sur adj in
/-- Deleting outside the piece leaves one more place for a crossing. -/
theorem outside (hm : IsEdgeMatching K M) (hc : matchedFinset M = univ.erase x)
    (hx : π x ∉ P.X) :
    (cross M (reps π P.X)).card + P.X.card + P.cost ≤ (reps π P.X).card + 1 := by
  have h := crossing_bound P π sur adj hm hc (fun he => hx (mem_union_right _ he))
  rwa [erase_eq_of_notMem (fun he => hx (mem_reps.mp he) : x ∉ reps π P.X)] at h

end MAP.RevCount
