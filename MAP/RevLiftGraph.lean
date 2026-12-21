/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.RevLiftSuffix
public import MAP.LiftGraph
public import MAP.Recursion

/-!
# Assigning representatives before the suffix lift

There is one output position for each vertex of the inner graph and
each nonroot vertex of the quotient expansion. Outside names are fixed.
The other names depend only on the matching partner, never on a vertex
to be exposed later.
-/

@[expose] public section
namespace MAP.RevLift

open Finset MAP.Matching MAP.Twins Cslib.Combinatorics.HamiltonianAndGallai

variable {V U W : Type} [DecidableEq V] {G : SimpleGraph V} {X : Finset V}
    [Fintype W] [DecidableEq W] {K : SimpleGraph W} [DecidableRel K.Adj]
    {q : W → Mass.Quotient X} {r : W} {M : Finset (Sym2 W)}

/-- Positions projecting to the contracted vertex receive a fresh copy
of an attachment of their mate. When both ends project there, they
receive copies of the same original vertex. -/
theorem representatives
    (hx : X.Nonempty) (hr : q r = none)
    (hq : ∀ a b, K.Adj a b ↔ a ≠ b ∧
      (q a = q b ∨ (Mass.contractGraph G X).Adj (q a) (q b)))
    (hm : IsEdgeMatching K M) :
    ∃ f : W → V,
      (∀ a v, q a = some v → f a = v.val) ∧
      (∀ a b, s(a,b) ∈ M → f a = f b ∨ G.Adj (f a) (f b)) ∧
      (∀ a b, K.Adj a b → (b ≠ r ∧ (f a = f b ∨ G.Adj (f a) (f b))) ∨
        ∃ x ∈ X, f a = x ∨ G.Adj (f a) x) := by
  obtain ⟨x,hx⟩ := hx
  have ports (v : {y : V // y ∉ X}) :
      ∃ u ∈ X, (Mass.contractGraph G X).Adj none (some v) → G.Adj u v.val := by
    by_cases h : (Mass.contractGraph G X).Adj none (some v)
    · obtain ⟨u,hu,ha⟩ := Lift.attach_adj G h
      exact ⟨u,hu,fun _ => ha⟩
    exact ⟨x,hx,fun h' => (h h').elim⟩
  choose port hp ha using ports
  have mates (a : W) : ∃ b : W, ∀ c, s(a,c) ∈ M → b = c := by
    by_cases h : ∃ b, s(a,b) ∈ M
    · obtain ⟨b,hb⟩ := h
      exact ⟨b,fun _ hc => edgeMatching_eq_of_mk_mem hm hb hc⟩
    exact ⟨r,fun c hc => (h ⟨c,hc⟩).elim⟩
  choose mate hmate using mates
  let f (a : W) := ((q a).map Subtype.val).getD (((q (mate a)).map port).getD x)
  have plain (a v) (hv : q a = some v) : f a = v.val := by simp [f,hv]
  have marked (a) (h : q a = none) : f a ∈ X := by
    cases he : q (mate a) with
    | none => simpa [f,h,he] using hx
    | some v => simpa [f,h,he] using hp v
  have forget (a b) (e : K.Adj a b) (v w) (hv : q a = some v) (hw : q b = some w) :
      f a = f b ∨ G.Adj (f a) (f b) := by
    rw [plain a v hv,plain b w hw]
    have h := ((hq a b).mp e).2
    rw [hv,hw] at h
    exact h.imp (fun h => congrArg Subtype.val (Option.some.inj h)) (Lift.outside_adj G)
  have near (a b) (e : K.Adj a b) (v) (hn : q a = none) (hv : q b = some v) :
      G.Adj (port v) v.val := by
    have h := ((hq a b).mp e).2
    rw [hn,hv] at h
    exact ha v (h.resolve_left (by simp))
  have paired (a b) (h : s(a,b) ∈ M) (hn : q a = none) :
      f a = f b ∨ G.Adj (f a) (f b) := by
    cases he : q b with
    | none =>
      have h' : s(b,a) ∈ M := by rwa [Sym2.eq_swap]
      exact .inl (by simp [f,hn,he,hmate a b h,hmate b a h'])
    | some v =>
      have h' := near a b (K.mem_edgeFinset.mp (hm.1 h)) v hn he
      exact .inr (by simpa [f,hn,he,hmate a b h] using h')
  refine ⟨f,plain,?_,?_⟩
  · intro a b h
    cases hv : q a with
    | none => exact paired a b h hv
    | some v =>
      cases hw : q b with
      | none =>
        have h' : s(b,a) ∈ M := by rwa [Sym2.eq_swap]
        exact (paired b a h' hw).imp Eq.symm SimpleGraph.Adj.symm
      | some w => exact forget a b (K.mem_edgeFinset.mp (hm.1 h)) v w hv hw
  · intro a b e
    cases hv : q a with
    | none => exact .inr ⟨f a,marked a hv,.inl rfl⟩
    | some v =>
      cases hw : q b with
      | none =>
        exact .inr ⟨port v,hp v,.inr (by rw [plain a v hv]; exact (near b a e.symm v hw hv).symm)⟩
      | some w =>
        exact .inl ⟨fun h => by rw [h,hr] at hw; contradiction,forget a b e v w hv hw⟩

/-- The simple graph on representatives named by π. -/
def namedGraph (G : SimpleGraph V) (π : U → V) : SimpleGraph U where
  Adj a b := a ≠ b ∧ (π a = π b ∨ G.Adj (π a) (π b))
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.imp Eq.symm SimpleGraph.Adj.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance namedGraphDec [DecidableEq U] [DecidableRel G.Adj] (π : U → V) :
    DecidableRel (namedGraph G π).Adj := by
  intro a b
  unfold namedGraph
  dsimp only
  infer_instance

variable [Fintype U] [DecidableEq U] [DecidableRel G.Adj]

private theorem inner {T : Type} [Fintype T] [DecidableEq T]
    {J : SimpleGraph U} [DecidableRel J.Adj] (g : U ↪ T)
    (π : T → V) (hc : IsFactorCritical J)
    (hadj : ∀ a b, J.Adj a b ↔ a ≠ b ∧ (π (g a) = π (g b) ∨ G.Adj (π (g a)) (π (g b)))) :
    IsFactorCritical ((namedGraph G π).induce (↑(univ.map g) : Set T)) := by
  have ha (a b) : J.Adj a b ↔ (namedGraph G π).Adj (g a) (g b) := by
    rw [hadj]
    exact and_congr_left' (Iff.symm g.injective.ne_iff)
  obtain ⟨⟨u⟩,hdel⟩ := (factorCritical_iff J).mp hc
  refine (factorCritical_induce_iff _ _).mpr ⟨⟨g u,mem_map.mpr ⟨u,mem_univ _,rfl⟩⟩,?_⟩
  intro t ht
  obtain ⟨a,_,rfl⟩ := mem_map.mp ht
  rw [← map_erase]
  exact (exists_matching_map_iff g ha _).mp (hdel a)

/-- The contraction lift uses all the inner positions and exactly one
position for each nonroot vertex of the outer expansion. -/
theorem liftExpansion : LiftExpansion := by
  intro V _ _ G _ X c d hx _ localExp quotientExp
  obtain ⟨U,finU,decU,J,dJ,π,hJ,hπ,hπGraph,hu⟩ := localExp
  obtain ⟨W,finW,decW,K,dK,q,hK,hq,hqGraph,hw⟩ := quotientExp
  have sur : Function.Surjective q := by
    intro b
    obtain ⟨a,_,ha⟩ := mem_image.mp (show b ∈ univ.image q by rw [hq]; exact mem_univ _)
    exact ⟨a,ha⟩
  obtain ⟨r,hr⟩ := sur none
  obtain ⟨M,hm,hcov⟩ := ((factorCritical_iff K).mp hK).2 r
  obtain ⟨f,hplain,hpair,hnext⟩ := representatives hx hr hqGraph hm
  obtain ⟨u⟩ := ((factorCritical_iff J).mp hJ).1
  let R := univ.erase r
  let T := U ⊕ ↥R
  let g : U ↪ T := Function.Embedding.inl
  let S := univ.map g
  let name : T → V := Sum.elim π (fun w => f w.val)
  let H := namedGraph G name
  let p (w : W) : T := if h : w = r then g u else .inr ⟨w,mem_erase.mpr ⟨h,mem_univ _⟩⟩
  have hn (w) (h : w ≠ r) : name (p w) = f w := by simp [p,h,name]
  have hinj (a b) (ha : a ≠ r) (hb : b ≠ r) (he : p a = p b) : a = b := by
    simp [p,ha,hb] at he
    exact congrArg Subtype.val (Sum.inr.inj he)
  have hout (a) (ha : a ≠ r) : p a ∉ S := by
    intro h
    obtain ⟨w,_,he⟩ := mem_map.mp h
    simp [g,p,ha] at he
    exact Sum.inl_ne_inr he
  have hsurj (t : T) (ht : t ∉ S) : ∃ a ≠ r, p a = t := by
    cases t with
    | inl v => exact (ht (mem_map.mpr ⟨v,mem_univ _,rfl⟩)).elim
    | inr w =>
      have hw := (mem_erase.mp w.property).1
      exact ⟨w.val,hw,by simp [p,hw]⟩
  have off (a b) (h : s(a,b) ∈ M) : a ≠ r := by
    have h' : a ∈ matchedFinset M := mem_filter.mpr ⟨mem_univ _,_,h,Sym2.mem_mk_left ..⟩
    rw [hcov] at h'
    exact (mem_erase.mp h').1
  have critical : IsFactorCritical H := by
    refine factorCritical_suffix_lift hK hm hcov (inner (G := G) g name hJ hπGraph)
      hinj hout hsurj ?_ ?_
    · intro a b h
      have ha := off a b h
      have hb := off b a (by rwa [Sym2.eq_swap])
      refine ⟨fun e => (K.mem_edgeFinset.mp (hm.1 h)).ne (hinj _ _ ha hb e),?_⟩
      rw [hn _ ha,hn _ hb]
      exact hpair a b h
    · intro a b ha e
      rcases hnext a b e with ⟨hb,he⟩ | ⟨x,hx,he⟩
      · refine .inl ⟨hb,fun h => e.ne (hinj _ _ ha hb h),?_⟩
        rw [hn _ ha,hn _ hb]
        exact he
      · obtain ⟨v,_,rfl⟩ := mem_image.mp (hπ.symm ▸ hx : x ∈ univ.image π)
        have hv : g v ∈ S := mem_map.mpr ⟨v,mem_univ _,rfl⟩
        refine .inr ⟨g v,hv,fun h => hout a ha (h.symm ▸ hv),?_⟩
        rw [hn _ ha]
        exact he
  refine ⟨T,inferInstance,inferInstance,H,inferInstance,name,critical,?_,fun _ _ => Iff.rfl,?_⟩
  · apply eq_univ_of_forall
    intro v
    by_cases hv : v ∈ X
    · obtain ⟨a,_,rfl⟩ := mem_image.mp (hπ.symm ▸ hv : v ∈ univ.image π)
      exact mem_image.mpr ⟨g a,mem_univ _,rfl⟩
    obtain ⟨a,ha⟩ := sur (some ⟨v,hv⟩)
    have hne : a ≠ r := fun h => by rw [h,hr] at ha; contradiction
    exact mem_image.mpr ⟨p a,mem_univ _,(hn a hne).trans (hplain a _ ha)⟩
  · rw [card_univ] at hw
    rw [card_univ]
    change Fintype.card (U ⊕ ↥R) ≤ _
    rw [Fintype.card_sum,Fintype.card_coe,show R = univ.erase r from rfl,
      card_erase_of_mem (mem_univ r),card_univ]
    have := Mass.card_quotient X
    have := Fintype.card_pos_iff.mpr (show Nonempty W from ⟨r⟩)
    omega

end MAP.RevLift
