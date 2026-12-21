/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.EarDecomposition

/-!
# Contracting matched pairs into the exposed vertex

Start the ear construction with the entire fiber of the contracted vertex.
Every internal vertex of every subsequent ear therefore lies outside that
fiber. Projecting each ear preserves its length, even when its two ends
coincide after contraction.
-/

@[expose] public section
namespace MAP.Matching

open Finset
open Cslib.Combinatorics.HamiltonianAndGallai

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {p : V → W} {s : W}

/-- Each edge of a nonempty ear has at least one endpoint outside the fiber. -/
private theorem project_chain {a b : V} {L : List V}
    (hinj : ∀ x y, p x ≠ s → p x = p y → x = y)
    (hadj : ∀ x y, G.Adj x y → p x ≠ p y → H.Adj (p x) (p y))
    (hpath : (a :: (L ++ [b])).IsChain G.Adj) (hne : L ≠ [])
    (hoff : ∀ x ∈ L, p x ≠ s) :
    (p a :: (L.map p ++ [p b])).IsChain H.Adj := by
  induction L generalizing a with
  | nil => exact (hne rfl).elim
  | cons x L ih =>
    obtain ⟨hax,hpath⟩ := List.isChain_cons_cons.mp hpath
    have hx := hoff x List.mem_cons_self
    refine List.isChain_cons_cons.mpr ⟨hadj a x hax (fun h => hax.ne
      (hinj x a hx h.symm).symm),?_⟩
    by_cases h : L = []
    · subst L
      have hxb := (List.isChain_cons_cons.mp hpath).1
      exact List.isChain_cons_cons.mpr
        ⟨hadj x b hxb (fun e => hxb.ne (hinj x b hx e)),by simp⟩
    · exact ih hpath h (fun y hy => hoff y (List.mem_cons_of_mem _ hy))

variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    {M : Finset (Sym2 V)} {S T : Finset V} {r : V}

/-- Project an ear from an old set containing the whole contracted fiber. -/
private theorem project_step
    (hinj : ∀ x y, p x ≠ s → p x = p y → x = y)
    (hadj : ∀ x y, G.Adj x y → p x ≠ p y → H.Adj (p x) (p y))
    (hm : IsEdgeMatching G M) (step : EarStep G M S T)
    (hS : ∀ x, p x = s → x ∈ S)
    (hs : IsFactorCritical (H.induce (↑(S.image p) : Set W))) :
    IsFactorCritical (H.induce (↑(T.image p) : Set W)) := by
  obtain ⟨a,ha,b,hb,L,hpath,hd,hn,he,_,hne,rfl⟩ := step.chain hm
  have hoff (x) (hx : x ∈ L) : p x ≠ s :=
    fun h => disjoint_left.mp hd (hS x h) (List.mem_toFinset.mpr hx)
  have hnew : Disjoint (S.image p) (L.map p).toFinset := by
    refine disjoint_left.mpr ?_
    intro z hz h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    obtain ⟨x,hx,hxy⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    obtain rfl := hinj x y (hoff x hx) hxy
    exact disjoint_left.mp hd hy (List.mem_toFinset.mpr hx)
  have hn' : (L.map p).Nodup := hn.map_on (fun x hx y _ => hinj x y (hoff x hx))
  rw [image_union,← List.toFinset_map]
  exact factorCritical_add_odd_ear hs (mem_image_of_mem p ha) (mem_image_of_mem p hb)
    (project_chain hinj hadj hpath hne hoff) hnew hn' (by simpa using he)

/-- If the complement of the fiber of s is paired by a matching, then
collapsing that fiber to s preserves factor-criticality. -/
theorem factorCritical_contract_of_paired (hc : IsFactorCritical G)
    (hsurj : Function.Surjective p)
    (hinj : ∀ x y, p x ≠ s → p x = p y → x = y)
    (hadj : ∀ x y, G.Adj x y → p x ≠ p y → H.Adj (p x) (p y))
    (hm : IsEdgeMatching G M) (hp : Paired M (univ \ univ.filter (fun x => p x = s))) :
    IsFactorCritical H := by
  let S := univ.filter (fun x => p x = s)
  have hS (x) (h : p x = s) : x ∈ S := mem_filter.mpr ⟨mem_univ _,h⟩
  have him : S.image p = {s} := by
    ext z
    rw [mem_image,mem_singleton]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (mem_filter.mp hx).2
    · rintro rfl
      obtain ⟨x,hx⟩ := hsurj z
      exact ⟨x,hS x hx,hx⟩
  have hs : IsFactorCritical (H.induce (↑(S.image p) : Set W)) := by
    rw [him]
    refine (factorCritical_induce_iff H _).mpr ⟨⟨s,mem_singleton_self _⟩,?_⟩
    intro v hv
    obtain rfl := mem_singleton.mp hv
    exact ⟨∅,⟨empty_subset _,fun _ h => (notMem_empty _ h).elim⟩,by simp [matchedFinset]⟩
  have go {T : Finset V} (path : Relation.ReflTransGen (EarStep G M) S T) :
      (∀ x, p x = s → x ∈ T) ∧ IsFactorCritical (H.induce (↑(T.image p) : Set W)) := by
    induction path with
    | refl => exact ⟨hS,hs⟩
    | tail _ step ih =>
      exact ⟨fun x hx => step.strict.1 (ih.1 x hx),project_step hinj hadj hm step ih.1 ih.2⟩
  have hu := (go (ear_completion (fun v _ => ((factorCritical_iff G).mp hc).2 v) hm hp
    (subset_univ _))).2
  rw [image_univ_of_surjective hsurj] at hu
  exact (factorCritical_iff H).mpr ⟨⟨s⟩,fun v =>
    ((factorCritical_induce_iff H univ).mp hu).2 v (mem_univ _)⟩

/-- Contracting the exposed vertex r together with any set of whole matching
pairs preserves factor-criticality. Edges between distinct images are retained. -/
theorem factorCritical_contract (hc : IsFactorCritical G)
    (hm : IsEdgeMatching G M) (hcov : matchedFinset M = univ.erase r)
    (hsurj : Function.Surjective p) (hroot : p r = s)
    (hinj : ∀ x y, p x ≠ s → p x = p y → x = y)
    (hadj : ∀ x y, G.Adj x y → p x ≠ p y → H.Adj (p x) (p y))
    (hclose : ∀ x y, s(x,y) ∈ M → p x = s → p y = s) :
    IsFactorCritical H := by
  refine factorCritical_contract_of_paired (s := s) hc hsurj hinj hadj hm ?_
  intro x hx
  have hxs : p x ≠ s := fun h =>
    (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hxr : x ≠ r := fun h => hxs (h ▸ hroot)
  obtain ⟨y,_,he⟩ := paired_of_covered hcov x (mem_erase.mpr ⟨hxr,mem_univ _⟩)
  exact ⟨y,mem_sdiff.mpr ⟨mem_univ _,fun h => hxs (hclose y x (by rwa [Sym2.eq_swap])
    (mem_filter.mp h).2)⟩,he⟩

end MAP.Matching
