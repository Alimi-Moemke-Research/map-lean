/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Allowed

/-!
# A partition of contacts that forces a matching saving (Lemma 4.4)

An ear removes a connected set of representatives. This is the only
property of the order of its blocks needed below. A contact can name
several representatives, all of which are removed when the ear uses it.
-/

@[expose] public section
namespace MAP.Matching

open Finset SimpleGraph MAP.Separator MAP.Gallai
open Cslib.Combinatorics.HamiltonianAndGallai

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {J : SimpleGraph V} [DecidableRel J.Adj] {G : SimpleGraph W} [DecidableRel G.Adj]

/-- At least one of the odd parts must have an exit outside the embedded graph.
Otherwise all could only use F, even when a member of F is deleted. -/
theorem external_exit (f : V ↪ W) (adj : ∀ a b, G.Adj (f a) (f b) → J.Adj a b)
    (fc : IsFactorCritical G) {F : Finset V} {H : Finset (Finset V)}
    (hp : (H : Set (Finset V)).PairwiseDisjoint id)
    (hd : ∀ L ∈ H, Disjoint F L)
    (ho : ∀ L ∈ H, Odd L.card)
    (he : ∀ L ∈ H, neighborhood J L ⊆ F)
    (hne : F.Nonempty) (hsize : F.card ≤ H.card) :
    ∃ L ∈ H, ∃ v ∈ L, ∃ w ∉ univ.map f, G.Adj (f v) w := by
  by_contra hn
  obtain ⟨a,ha⟩ := hne
  obtain ⟨M,hm,hc⟩ := ((factorCritical_iff G).mp fc).2 (f a)
  have ex (L : ↥H) : ∃ w : ↥((F.map f).erase (f a)), Witness M (F.map f) (L.val.map f) w.val := by
    have exits : ∀ v ∈ L.val.map f, ∀ w, G.Adj v w → w ∉ L.val.map f → w ∈ F.map f := by
      intro v hv w hvw hw
      obtain ⟨b,hb,rfl⟩ := mem_map.mp hv
      have hw' : w ∈ univ.map f := by
        by_contra hout
        exact hn ⟨_,L.property,b,hb,w,hout,hvw⟩
      obtain ⟨c,_,rfl⟩ := mem_map.mp hw'
      refine mem_map.mpr ⟨c,he _ L.property (mem_neighborhood.mpr ⟨?_,b,hb,(adj _ _ hvw).symm⟩),rfl⟩
      exact fun h => hw (mem_map.mpr ⟨c,h,rfl⟩)
    obtain ⟨w,hw⟩ := witness_of_odd hm (by rw [card_map]; exact ho _ L.property) exits
    rcases hw with h | ⟨hw,hmiss⟩
    · obtain ⟨v,hv,hed⟩ := h.2
      have hmw : w ∈ matchedFinset M := mem_filter.mpr ⟨mem_univ _,_,hed,Sym2.mem_mk_left ..⟩
      rw [hc] at hmw
      exact ⟨⟨w,mem_erase.mpr ⟨(mem_erase.mp hmw).1,h.1⟩⟩,.inl h⟩
    · have hnot : w ≠ f a := fun e => disjoint_left.mp ((disjoint_map f).mpr (hd _ L.property))
        (mem_map.mpr ⟨a,ha,e.symm⟩) hw
      exact (hmiss (hc.symm ▸ mem_erase.mpr ⟨hnot,mem_univ _⟩)).elim
  choose g hg using ex
  have inj : Function.Injective g := by
    intro K L eq
    have h := hg K
    rw [eq] at h
    apply Subtype.ext
    apply Finset.map_injective f
    apply Witness.component_unique hm h (hg L)
    intro ne
    exact (disjoint_map f).mpr (hp K.property L.property fun e => ne (congrArg (Finset.map f) e))
  have hcard := Fintype.card_le_of_injective g inj
  simp only [Fintype.card_coe] at hcard
  have h := card_erase_add_one (mem_map.mpr ⟨a,ha,rfl⟩ : f a ∈ F.map f)
  rw [card_map] at h
  omega

/-- Some maximum matching saves one edge on removal of U. -/
def Saves (J : SimpleGraph V) [DecidableRel J.Adj] (U : Finset V) : Prop :=
  ∃ M, IsMaxEdgeMatching J M ∧
    ((∃ x ∈ U, x ∉ matchedFinset M) ∨ (∃ x ∈ U, ∃ y ∈ U, s(x,y) ∈ M))

/-- Any connected set meeting both sides of an allowed cut saves one edge. -/
theorem saves_of_crossing {L U : Finset V}
    (hal : ∀ v ∈ L, ∀ u ∉ L, J.Adj u v → Allowed J u v)
    (conn : (J.induce (U : Set V)).Connected) {a b : V}
    (ha : a ∈ U) (ha' : a ∉ L) (hb : b ∈ U) (hb' : b ∈ L) :
    Saves J U := by
  by_contra hn
  let T := univ.filter fun v : (U : Set V) => v.val ∈ L
  have ht : (⟨b,hb⟩ : (U : Set V)) ∈ T := mem_filter.mpr ⟨mem_univ _,hb'⟩
  have heq := eq_univ_of_closed _ conn ⟨_,ht⟩ (by
    intro x hx y hxy
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    by_contra hy
    obtain ⟨M,hm,he⟩ := hal _ (mem_filter.mp hx).2 _ hy (J.adj_symm hxy)
    exact hn ⟨M,hm,.inr ⟨_,y.property,_,x.property,he⟩⟩)
  have ht' : (⟨a,ha⟩ : (U : Set V)) ∈ T := by rw [heq]; exact mem_univ _
  exact ha' (mem_filter.mp ht').2

/-- The matching step of Lemma 4.4. The contacts are indexed by C and c
touches the representatives in B c. Every representative with an external
neighbor has a contact. For an ear it suffices to show that the removed
representatives induce a connected set containing both contact blocks. -/
theorem contact_partition {C : Type*} [Fintype C] [DecidableEq C] [Nontrivial C]
    (f : V ↪ W) (adj : ∀ a b, G.Adj (f a) (f b) → J.Adj a b)
    (fc : IsFactorCritical G) (conn : J.Connected) (B : C → Finset V)
    (hne : ∀ c, (B c).Nonempty)
    (contacts : ∀ v w, w ∉ univ.map f → G.Adj (f v) w → ∃ c, v ∈ B c) :
    ∃ T : Finset C, T.Nonempty ∧ T ≠ univ ∧
      ∀ a ∈ T, ∀ b ∉ T, ∀ U : Finset V, B a ⊆ U → B b ⊆ U →
        (J.induce (U : Set V)).Connected → Saves J U := by
  obtain ⟨c,d,hcd⟩ := exists_pair_ne C
  have hproper : ({c} : Finset C) ≠ univ := fun h =>
    hcd (mem_singleton.mp (show d ∈ ({c} : Finset C) by rw [h]; exact mem_univ _)).symm
  obtain ⟨i,hi⟩ := hne c
  by_cases hex : i ∈ gallaiD J
  · obtain ⟨M,hm,hmiss⟩ := (mem_gallaiD_iff J i).mp hex
    refine ⟨{c},singleton_nonempty _,hproper,?_⟩
    intro a ha b _ U hU _ _
    rw [mem_singleton.mp ha] at hU
    exact ⟨M,hm,.inl ⟨i,hU hi,hmiss⟩⟩
  obtain ⟨A,R,D,F,hb,_,hF,hmin,hal⟩ := allowed_edges conn hex
  let H := confined D (neighborhood J) F
  have hs : H ⊆ D := filter_subset _ _
  have hd (L) (hL : L ∈ H) : Disjoint F L :=
    (hb.ad.mono_left hF).mono_right fun _ hx => mem_biUnion.mpr ⟨L,hs hL,hx⟩
  obtain ⟨L,hL,j,hj,w,hw,hjw⟩ := external_exit (H := H) f adj fc
    (fun _ hx _ hy hne' => hb.pairwise (hs hx) (hs hy) hne') hd
    (fun _ h => hb.odd _ (hs h)) (fun _ h => (mem_filter.mp h).2)
    hmin.nonempty hmin.large
  have hout := hb.avoids (hs hL)
  obtain ⟨c',hc'⟩ := contacts j w hw hjw
  by_cases h : (B c ∩ L).Nonempty
  · obtain ⟨k,hk⟩ := h
    obtain ⟨hk,hkin⟩ := mem_inter.mp hk
    refine ⟨{c},singleton_nonempty _,hproper,?_⟩
    intro a ha b _ U hU _ hu
    rw [mem_singleton.mp ha] at hU
    exact saves_of_crossing (hal L hL) hu (hU hi) hout (hU hk) hkin
  let T := univ.filter fun a => (B a ∩ L).Nonempty
  have hc : c ∉ T := fun ht => h (mem_filter.mp ht).2
  refine ⟨T,⟨c',mem_filter.mpr ⟨mem_univ _,j,mem_inter.mpr ⟨hc',hj⟩⟩⟩,
    fun he => hc (by rw [he]; exact mem_univ _),?_⟩
  intro a ha b hb' U hU hU' hu
  obtain ⟨x,hx⟩ := (mem_filter.mp ha).2
  obtain ⟨y,hy⟩ := hne b
  exact saves_of_crossing (hal L hL) hu (hU' hy) (fun hy' => hb' (mem_filter.mpr
    ⟨mem_univ _,y,mem_inter.mpr ⟨hy,hy'⟩⟩)) (hU (mem_inter.mp hx).1) (mem_inter.mp hx).2

end MAP.Matching
