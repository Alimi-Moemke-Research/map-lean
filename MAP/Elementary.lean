/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.ElementaryBarrier

/-!
# A connected tough graph of even order is elementary

Fix a barrier at i. Its odd components are exactly the components after
deleting the barrier, and all their exits are allowed. An odd component
cannot have exits to two different allowed components. Otherwise splice
the two perfect matching witnesses along one allowed component. The
resulting perfect matching would use both exits, violating the injection
from the barrier to the odd components. Minimality now puts the entire
barrier in the allowed component of i.
-/

@[expose] public section
namespace MAP.Matching

open Finset SimpleGraph MAP.Separator MAP.Gallai
open Cslib.Combinatorics.HamiltonianAndGallai

variable {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : Finset (Sym2 V)} {K A C Z : Finset V} {D : Finset (Finset V)}
    {i a b v w : V}

private theorem max_iff_perfect (hc : 2 * maxMatchingSize G = Fintype.card V) :
    IsMaxEdgeMatching G M ↔ IsEdgeMatching G M ∧ matchedFinset M = univ := by
  constructor
  · rintro ⟨hm,he⟩
    refine ⟨hm,eq_univ_of_card _ ?_⟩
    rw [matchedFinset_card_eq_two_mul hm,he,hc]
  · rintro ⟨hm,he⟩
    refine ⟨hm,?_⟩
    have := matchedFinset_card_eq_two_mul hm
    rw [he,card_univ] at this
    omega

namespace Tough

variable (ht : Tough G) (hc : G.Connected) (he : Even (Fintype.card V))
include ht hc he

theorem perfect : ∃ M, IsEdgeMatching G M ∧ matchedFinset M = univ := by
  obtain ⟨M,hm⟩ := exists_isMaxEdgeMatching G
  exact ⟨M,(max_iff_perfect (ht.count hc he)).mp hm⟩

theorem allowed_iff :
    Allowed G a b ↔ ∃ M, IsEdgeMatching G M ∧ matchedFinset M = univ ∧ s(a,b) ∈ M := by
  simp only [Allowed,max_iff_perfect (ht.count hc he),and_assoc]

theorem nonexposable (i : V) : i ∉ gallaiD G := by
  intro hi
  obtain ⟨M,hm,hv⟩ := (mem_gallaiD_iff G i).mp hi
  have hp := ((max_iff_perfect (ht.count hc he)).mp hm).2
  exact hv (hp.symm ▸ mem_univ _)

end Tough

/-- A perfect matching containing a specified allowed edge restricts to
a perfect matching on any closed region containing the first endpoint. -/
private theorem matching_inside (hc : 2 * maxMatchingSize G = Fintype.card V)
    (hz : ∀ u ∈ Z, ∀ t, Allowed G u t → t ∈ Z)
    (ha : a ∈ Z) (hav : Allowed G a v) :
    ∃ M, IsEdgeMatching G M ∧ matchedFinset M = Z ∧ s(a,v) ∈ M := by
  obtain ⟨M,hm,hav⟩ := hav
  let N := M.filter fun e => ∀ x ∈ e, x ∈ Z
  have mem {u t} (hu : u ∈ Z) (hut : s(u,t) ∈ M) : s(u,t) ∈ N := by
    refine mem_filter.mpr ⟨hut,?_⟩
    intro x hx
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact hu
    · exact hz _ hu _ ⟨M,hm,hut⟩
  refine ⟨N,edgeMatching_subset hm.1 (filter_subset _ _),?_,mem ha hav⟩
  ext u
  constructor
  · intro hu
    obtain ⟨_,e,he,hue⟩ := mem_filter.mp hu
    exact (mem_filter.mp he).2 _ hue
  · intro hu
    have hh : u ∈ matchedFinset M := by rw [((max_iff_perfect hc).mp hm).2]; exact mem_univ _
    obtain ⟨_,e,he,hue⟩ := mem_filter.mp hh
    obtain ⟨t,rfl⟩ := Sym2.mem_iff_exists.mp hue
    exact mem_filter.mpr ⟨mem_univ _,_,mem hu he,Sym2.mem_mk_left ..⟩

/-- Perfect matchings can be spliced along any set closed under allowed
edges, preserving one prescribed edge on each side. -/
private theorem splice (hc : 2 * maxMatchingSize G = Fintype.card V)
    (hz : ∀ u ∈ Z, ∀ t, Allowed G u t → t ∈ Z)
    (ha : a ∈ Z) (hb : b ∉ Z) (hav : Allowed G a v) (hbw : Allowed G b w) :
    ∃ M, IsMaxEdgeMatching G M ∧ s(a,v) ∈ M ∧ s(b,w) ∈ M := by
  have hc' : ∀ u ∈ Zᶜ, ∀ t, Allowed G u t → t ∈ Zᶜ := by
    intro u hu t hut
    have htu : Allowed G t u := SimpleGraph.Adj.symm (G := allowedGraph G) hut
    exact mem_compl.mpr (fun ht => (mem_compl.mp hu) (hz _ ht _ htu))
  obtain ⟨M,hm,hM,hav⟩ := matching_inside hc hz ha hav
  obtain ⟨N,hn,hN,hbw⟩ := matching_inside hc hc' (mem_compl.mpr hb) hbw
  refine ⟨M ∪ N,(max_iff_perfect hc).mpr ⟨matching_union hm hn ?_,?_⟩,
    mem_union_left _ hav,mem_union_right _ hbw⟩
  · rw [hM,hN]
    exact disjoint_compl_right
  · rw [covered_union,hM,hN,union_compl]

namespace Barrier

variable (h : Barrier G i A C D)
include h

private theorem assignment (hm : IsMaxEdgeMatching G M) :
    ∃ f : ↥A → ↥D, Function.Injective f ∧ ∀ a, ∃ v ∈ (f a).val, s(a.val,v) ∈ M :=
  separator_assignment hm.1 h.pairwise (fun _ hK => h.disjoint_component hK)
    h.odd h.exits (by rw [hm.2]; exact h.count)

private theorem same_exit (hm : IsMaxEdgeMatching G M) (hK : K ∈ D)
    (ha : a ∈ A) (hb : b ∈ A) (hv : v ∈ K) (hw : w ∈ K)
    (hav : s(a,v) ∈ M) (hbw : s(b,w) ∈ M) : a = b := by
  obtain ⟨f,hi,hf⟩ := h.assignment hm
  have eq (x : ↥A) {y : V} (hy : y ∈ K) (hxy : s(x.val,y) ∈ M) :
      f x = ⟨K,hK⟩ := by
    obtain ⟨z,hz,hxz⟩ := hf x
    have hzy := edgeMatching_eq_of_mk_mem hm.1 hxz hxy
    apply Subtype.ext
    by_contra hn
    exact disjoint_left.mp (h.pairwise (f x).property hK hn) hz (hzy.symm ▸ hy)
  exact congrArg Subtype.val
    (hi ((eq ⟨a,ha⟩ hv hav).trans (eq ⟨b,hb⟩ hw hbw).symm))

private theorem confined_of_exit (ht : Tough G)
    (hz : ∀ u ∈ Z, ∀ t, Allowed G u t → t ∈ Z)
    (hK : K ∈ D) (ha : a ∈ A) (haZ : a ∈ Z) (hv : v ∈ K) (hav : Allowed G a v) :
    K ∈ confined D (neighborhood G) (A ∩ Z) := by
  refine mem_filter.mpr ⟨hK,?_⟩
  intro b hb
  have hbA := h.neighbors_subset hK hb
  refine mem_inter.mpr ⟨hbA,?_⟩
  by_contra hbZ
  obtain ⟨hbK,w,hw,hadj⟩ := mem_neighborhood.mp hb
  have hbw := h.allowed_exit ht hK hw hbK hadj
  obtain ⟨M,hm,hma,hmb⟩ := splice (h.exact_count ht) hz haZ hbZ hav hbw
  exact hbZ (h.same_exit hm hK ha hbA hv hw hma hmb ▸ haZ)

/-- Every vertex of the barrier lies in the same allowed component as i. -/
theorem subset_closed (ht : Tough G)
    (hz : ∀ u ∈ Z, ∀ t, Allowed G u t → t ∈ Z) (hi : i ∈ Z) : A ⊆ Z := by
  obtain ⟨M,hm⟩ := exists_isMaxEdgeMatching G
  obtain ⟨f,hinj,hf⟩ := h.assignment hm
  let g : ↥(A ∩ Z) → ↥A := fun a => ⟨a.val,(mem_inter.mp a.property).1⟩
  have hg (a : ↥(A ∩ Z)) : (f (g a)).val ∈ confined D (neighborhood G) (A ∩ Z) := by
    obtain ⟨v,hv,hav⟩ := hf (g a)
    exact h.confined_of_exit ht hz (f (g a)).property (g a).property
      (mem_inter.mp a.property).2 hv ⟨M,hm,hav⟩
  have lower : (A ∩ Z).card ≤ (confined D (neighborhood G) (A ∩ Z)).card := by
    apply card_le_card_of_injective (f := fun a => ⟨(f (g a)).val,hg a⟩)
    intro a b hab
    have hv := congrArg Subtype.val hab
    have eq : f (g a) = f (g b) := Subtype.ext hv
    have hg := congrArg Subtype.val (hinj eq)
    exact Subtype.ext hg
  have hs : A ⊆ A ∩ Z := by
    by_contra hn
    exact lower.not_gt ((h.minimal ht).smaller (A ∩ Z) ⟨i,mem_inter.mpr ⟨h.mem,hi⟩⟩
      ⟨inter_subset_left,hn⟩)
  exact hs.trans inter_subset_right

end Barrier

namespace Tough

variable (ht : Tough G) (hc : G.Connected) (he : Even (Fintype.card V))
include ht hc he

/-- Each adjacency of G can be replaced by a walk of allowed edges. -/
theorem allowed_reachable (hadj : G.Adj i v) : (allowedGraph G).Reachable i v := by
  classical
  let Z := univ.filter fun u => (allowedGraph G).Reachable i u
  have hz : ∀ u ∈ Z, ∀ t, Allowed G u t → t ∈ Z := by
    intro u hu t hut
    have hr : (allowedGraph G).Reachable i u := (mem_filter.mp hu).2
    exact mem_filter.mpr ⟨mem_univ _,hr.trans
      (show (allowedGraph G).Adj u t from hut).reachable⟩
  have hi : i ∈ Z := mem_filter.mpr ⟨mem_univ _,SimpleGraph.Reachable.rfl⟩
  obtain ⟨A,C,D,h⟩ : ∃ A C D, Barrier G i A C D :=
    ⟨_,_,_,barrier_of_nonexposable (ht.nonexposable hc he i)⟩
  by_cases hv : v ∈ A
  · exact (mem_filter.mp (h.subset_closed ht hz hi hv)).2
  have hm : v ∈ D.biUnion id := by
    rw [h.components_eq ht,biUnion_components]
    exact mem_sdiff.mpr ⟨mem_univ _,hv⟩
  obtain ⟨K,hK,hvK⟩ := mem_biUnion.mp hm
  exact (mem_filter.mp (hz _ hi _ (h.allowed_exit ht hK hvK (h.avoids hK) hadj))).2

/-- A connected tough graph of even order is elementary. Its perfect
matching edges form a connected spanning subgraph. -/
theorem allowed_connected : (allowedGraph G).Connected := by
  refine { preconnected := ?_, nonempty := hc.nonempty }
  intro u v
  obtain ⟨p⟩ := hc.preconnected u v
  induction p with
  | nil => exact .rfl
  | cons h _ ih => exact (ht.allowed_reachable hc he h).trans ih

end Tough

end MAP.Matching
