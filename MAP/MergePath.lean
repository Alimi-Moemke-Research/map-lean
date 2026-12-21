/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.EarDecomposition
public import MAP.Expose

/-!
# Shortening an alternating path through a flexible pair

Read a path from the missed vertex towards the root. A suffix can expose
its first vertex using only pairs drawn from its support. When a suffix
meets the contracted region, it can also expose the first endpoint of
the new flexible pair. Subsequent visits can therefore skip the entire
segment between the first and last visits.
-/

@[expose] public section
namespace MAP.Matching

open Finset Cslib.Combinatorics.HamiltonianAndGallai

variable {V W : Type} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {J : Finset (Sym2 W)} {s u v w a b : W} {B C : Finset W}

private def Route (H : SimpleGraph W) [DecidableRel H.Adj] (J : Finset (Sym2 W))
    (s x : W) (B : Finset W) : Prop :=
  ∃ U ⊆ B, Paired J U ∧ x ∈ insert s U ∧ Matchable H ((insert s U).erase x)

private theorem Route.nil : Route H J s s B := by
  refine ⟨∅,empty_subset _,fun _ h => (notMem_empty _ h).elim,mem_insert_self ..,∅,
    ⟨empty_subset _,fun _ h => (notMem_empty _ h).elim⟩,?_⟩
  simp [matchedFinset]

private theorem Route.mono (h : Route H J s u B) (hsub : B ⊆ C) : Route H J s u C := by
  obtain ⟨U,hu,hp,hx,hm⟩ := h
  exact ⟨U,hu.trans hsub,hp,hx,hm⟩

private theorem Route.push (hj : IsEdgeMatching H J) (hs : matchedFinset J = univ.erase s)
    (huv : s(u,v) ∈ J) (hvw : H.Adj v w) (hu : u ∉ B) (hv : v ∉ B)
    (h : Route H J s w B) : Route H J s u (insert u (insert v B)) := by
  obtain ⟨U,hU,hp,hw,hm⟩ := h
  have hn : u ≠ v := (show H.Adj u v from H.mem_edgeFinset.mp (hj.1 huv)).ne
  have hns {z} (hz : z ∈ s(u,v)) : z ≠ s := by
    have hm : z ∈ matchedFinset J := mem_filter.mpr ⟨mem_univ _,_,huv,hz⟩
    rw [hs] at hm
    exact (mem_erase.mp hm).1
  have hu' : u ∉ insert s U := fun h =>
    (mem_insert.mp h).elim (hns (Sym2.mem_mk_left ..)) (fun h => hu (hU h))
  have hv' : v ∉ insert s U := fun h =>
    (mem_insert.mp h).elim (hns (Sym2.mem_mk_right ..)) (fun h => hv (hU h))
  have hd : Disjoint ({v,w} : Finset W) ((insert s U).erase w) := by
    simp [disjoint_insert_left,hv']
  refine ⟨{u,v} ∪ U,?_,paired_union (paired_pair huv) hp,by simp,?_⟩
  · simp only [insert_union,singleton_union]
    exact insert_subset_insert u (insert_subset_insert v hU)
  have he : (insert s ({u,v} ∪ U)).erase u = {v,w} ∪ ((insert s U).erase w) := by
    ext z
    simp only [mem_erase,mem_insert,mem_union,mem_singleton] at *
    grind
  rw [he]
  exact (matchable_pair hvw).union hm hd

private theorem Route.exposed (hj : IsEdgeMatching H J) (hs : matchedFinset J = univ.erase s)
    (h : Route H J s u B) : u ∈ gallaiD H := by
  obtain ⟨U,_,hp,hu,hm⟩ := h
  have closed (x) (hx : x ∈ U) (y) (hxy : s(x,y) ∈ J) : y ∈ U := by
    obtain ⟨z,hz,hxz⟩ := hp x hx
    exact (edgeMatching_eq_of_mk_mem hj hxz hxy) ▸ hz
  obtain ⟨P,hP,hcover⟩ := restrict_complement hj closed
  rw [hs] at hcover
  have hout : Matchable H (univ.erase s \ U) := ⟨P,hP,hcover⟩
  have hd : Disjoint ((insert s U).erase u) (univ.erase s \ U) := by
    apply disjoint_left.mpr
    simp only [mem_erase,mem_insert,mem_sdiff,mem_univ]
    grind
  have he : (insert s U).erase u ∪ (univ.erase s \ U) = univ.erase u := by
    ext z
    simp only [mem_union,mem_erase,mem_insert,mem_sdiff,mem_univ] at *
    grind
  obtain ⟨N,hN,hn⟩ := hm.union hout hd
  rw [he] at hn
  have hnear := card_erase_add_one (mem_univ u)
  rw [← hn,matchedFinset_card_eq_two_mul hN,card_univ] at hnear
  exact (mem_gallaiD_iff H u).mpr
    ⟨N,near_perfect_edge_max hN hnear,by rw [hn]; exact notMem_erase _ _⟩

private def shadow (p : V → W) (a b : W) (L : List V) : Finset W :=
  univ.filter fun w => w ∈ L.map p ∨ (w = b ∧ a ∈ L.map p)

private def Ready (H : SimpleGraph W) [DecidableRel H.Adj] (J : Finset (Sym2 W))
    (p : V → W) (a b : W) (r : V) (L : List V) : Prop :=
  Route H J (p r) (p (L.headD r)) (shadow p a b L) ∧
  (a ∈ L.map p → Route H J (p r) a (shadow p a b L))

variable {p : V → W} {r x y : V} {L : List V}

private theorem mem_shadow : w ∈ shadow p a b L ↔ w ∈ L.map p ∨ (w = b ∧ a ∈ L.map p) := by
  simp only [shadow,mem_filter,mem_univ,true_and]

variable {G : SimpleGraph V} {M N : Finset (Sym2 V)}
    (hj : IsEdgeMatching H J) (hs : matchedFinset J = univ.erase (p r))
    (hab : s(a,b) ∈ J) (hr : p r ≠ a) (hb : ∀ x, p x ≠ b)
    (hi : ∀ x y, p x ≠ a → p x = p y → x = y)
    (hpair : ∀ x y, s(x,y) ∈ M →
      (p x = a ∧ p y = a) ∨ (p x ≠ a ∧ p y ≠ a ∧ s(p x,p y) ∈ J))
    (hadj : ∀ x y, G.Adj x y → p x ≠ a → H.Adj (p x) (p y))
    (hexit : ∀ x y, G.Adj x y → p x = a → p y ≠ a → H.Adj b (p y))

include hj hs hab hr hb hi hpair hadj hexit in
private theorem ready_push (hxy : s(x,y) ∈ M) (hyz : G.Adj y (L.headD r))
    (hnd : (x :: y :: L).Nodup) (h : Ready H J p a b r L) :
    Ready H J p a b r (x :: y :: L) := by
  have hsub : shadow p a b L ⊆ shadow p a b (x :: y :: L) := by
    intro w hw
    simp only [mem_shadow,List.map_cons,List.mem_cons] at hw ⊢
    grind
  have hx : p x ∈ shadow p a b (x :: y :: L) := mem_shadow.mpr (.inl List.mem_cons_self)
  have hy : p y ∈ shadow p a b (x :: y :: L) :=
    mem_shadow.mpr (.inl (List.mem_cons_of_mem _ List.mem_cons_self))
  rcases hpair x y hxy with ⟨hxa,hya⟩ | ⟨hxa,hya,hxy'⟩
  · have ha : Route H J (p r) a (shadow p a b (x :: y :: L)) := by
      by_cases hseen : a ∈ L.map p
      · exact (h.2 hseen).mono hsub
      have hz : p (L.headD r) ≠ a := by
        cases L with
        | nil => exact hr
        | cons z l => exact fun he => hseen (List.mem_cons.mpr (.inl he.symm))
      have ha' : a ∉ shadow p a b L := by simp [mem_shadow,hseen]
      have hb' : b ∉ shadow p a b L := by
        simp only [mem_shadow,hseen,and_false,or_false,List.mem_map]
        exact fun ⟨z,_,he⟩ => hb z he
      have hb'' : b ∈ shadow p a b (x :: y :: L) :=
        mem_shadow.mpr (.inr ⟨rfl,List.mem_cons.mpr (.inl hxa.symm)⟩)
      exact (Route.push hj hs hab (hexit _ _ hyz hya hz) ha' hb' h.1).mono
        (insert_subset (hxa ▸ hx) (insert_subset hb'' hsub))
    exact ⟨by simpa only [List.headD_cons,hxa] using ha,fun _ => ha⟩
  · have avoid {u : V} (hu : p u ≠ a) (hn : u ∉ L) : p u ∉ shadow p a b L := by
      intro hu'
      obtain ⟨v,hv,he⟩ := List.mem_map.mp
        ((mem_shadow.mp hu').resolve_right (fun h => hb u h.1))
      exact hn ((hi u v hu he.symm).symm ▸ hv)
    obtain ⟨hnx,hny,_⟩ := (show x ∉ y :: L ∧ y ∉ L ∧ L.Nodup by
      simpa only [List.nodup_cons] using hnd)
    refine ⟨(Route.push hj hs hxy' (hadj _ _ hyz hya)
      (avoid hxa (fun hx => hnx (List.mem_cons_of_mem _ hx))) (avoid hya hny) h.1).mono
      (insert_subset hx (insert_subset hy hsub)),?_⟩
    intro hseen
    exact (h.2 (by simpa [Ne.symm hxa,Ne.symm hya] using hseen)).mono hsub

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

include hj hs hab hr hb hi hpair hadj hexit in
omit [DecidableEq V] in
private theorem ready_of_path (hn : IsEdgeMatching G N) (hp : AlternatingPairs M N r L)
    (hnd : L.Nodup) : Ready H J p a b r L := by
  induction hp with
  | last hxy hyz =>
    exact ready_push hj hs hab hr hb hi hpair hadj hexit hxy
      (G.mem_edgeFinset.mp (hn.1 hyz)) hnd ⟨Route.nil,by simp⟩
  | step hxy hyz _ ih =>
    exact ready_push hj hs hab hr hb hi hpair hadj hexit hxy
      (G.mem_edgeFinset.mp (hn.1 hyz)) hnd (ih hnd.of_cons.of_cons)

include hj hs hab hr hb hi hpair hadj hexit in
/-- Contract a union of matched pairs to one flexible pair. Each vertex of
the union maps to a, and the other endpoint b accepts all its exits. -/
theorem merge_exposed (hm : IsEdgeMatching G M) (hc : matchedFinset M = univ.erase r)
    (hx : x ∈ gallaiD G) : p x ∈ gallaiD H := by
  by_cases hxr : x = r
  · subst x
    exact Route.exposed hj hs (Route.nil (B := ∅))
  obtain ⟨N,hn,hN⟩ := (mem_gallaiD_iff G x).mp hx
  have he := card_erase_add_one (mem_univ r)
  rw [← hc,matchedFinset_card_eq_two_mul hm,card_univ] at he
  have hn' := covered_erase hn.1 (by rw [hn.2,← (near_perfect_edge_max hm he).2]; exact he) hN
  have hmiss (w : V) (_ : w ∈ univ.erase r) (hw : s(x,w) ∈ N) : False :=
    hN (mem_filter.mpr ⟨mem_univ _,_,hw,Sym2.mem_mk_left ..⟩)
  have hcover (v : V) (_ : v ∈ univ.erase r) (hvx : v ≠ x) :
      ∃ w ∈ univ.erase r ∪ {r}, s(v,w) ∈ N := by
    obtain ⟨w,_,hw⟩ := paired_of_covered hn' v (mem_erase.mpr ⟨hvx,mem_univ _⟩)
    exact ⟨w,by by_cases h : w = r <;> simp [h],hw⟩
  obtain ⟨u,hu,l,hnd,_,hp⟩ := trace_alternating_pairs hm hn.1 (paired_of_covered hc)
    (mem_erase.mpr ⟨hxr,mem_univ _⟩) hmiss hcover
  obtain rfl := mem_singleton.mp hu
  exact Route.exposed hj hs
    (ready_of_path hj hs hab hr hb hi hpair hadj hexit hn.1 hp hnd).1

end MAP.Matching
