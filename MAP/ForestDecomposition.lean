/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.ForestPaths
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Each free component is one path

Take a simple path between the terminal vertices. Its support contains
all the degree deficit of the component. The path edges already account
for the whole degree sum on this support, so no free edge leaves it.
The count of labels also rules out duplicate free labels on the path.
-/

@[expose] public section
namespace MAP.Forest

open Finset Cslib.Multigraph

variable {V F E : Type} [Fintype F] [Fintype V] [DecidableEq V]
    {G : Network V F E} {K S : Finset V} {u v : V}


/-- A nonempty partial vertex set of a component can be enlarged by one
new vertex and at least one new internal label at each step. -/
private theorem grow_bound (hK : K ∈ parts G) (S : Finset V) (hs : S ⊆ K) (hn : S.Nonempty) :
    K.card + (edges G S).card ≤ S.card + (edges G K).card := by
  by_cases hk : K ⊆ S
  · rw [Subset.antisymm hk hs]
  obtain ⟨u,hu⟩ := hn
  obtain ⟨v,hv,hv'⟩ := not_subset.mp hk
  obtain ⟨f,hf,hfK⟩ := split_exits hK S (hs hu) hv hu hv'
  obtain ⟨a,ha,b,hb,hab⟩ := mem_edgeCut.mp hf
  have hb' : b ∉ S := mem_compl.mp hb
  have hbK : b ∈ K := mem_edges.mp hfK b (by rw [hab]; exact Sym2.mem_mk_right ..)
  have he : edges G S ⊂ edges G (insert b S) := by
    refine ⟨fun _ h => mem_edges.mpr fun x hx => mem_insert_of_mem (mem_edges.mp h x hx),?_⟩
    intro ht
    have hnew : f ∈ edges G (insert b S) := by
      apply mem_edges.mpr
      rw [hab]
      intro x hx
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact mem_insert_of_mem ha
      · exact mem_insert_self _ _
    exact hb' (mem_edges.mp (ht hnew) b (by rw [hab]; exact Sym2.mem_mk_right ..))
  have ih := grow_bound hK (insert b S) (insert_subset hbK hs) (insert_nonempty _ _)
  rw [card_insert_of_notMem hb'] at ih
  have := card_lt_card he
  omega
termination_by K.card - S.card
decreasing_by
  have := card_lt_card (show S ⊂ K from ⟨hs,hk⟩)
  rw [card_insert_of_notMem hb']
  omega

theorem part_order_le (hK : K ∈ parts G) : K.card ≤ (edges G K).card + 1 := by
  obtain ⟨a,ha⟩ := part_nonempty hK
  have := grow_bound hK {a} (singleton_subset_iff.mpr ha) (singleton_nonempty a)
  rw [card_singleton] at this
  omega

/-- The componentwise definition is equivalent to the global labelled
forest count, including isolated vertices. -/
theorem isForest_iff_count (G : Network V F E) :
    IsForest G ↔ Fintype.card F + (parts G).card = Fintype.card V := by
  classical
  refine ⟨IsForest.count,fun he K hK => ?_⟩
  have hp : (parts G : Set (Finset V)).PairwiseDisjoint (edges G) := by
    intro L hL T hT hn
    refine disjoint_left.mpr fun f hf hf' => ?_
    obtain ⟨a,b,hab⟩ : ∃ a b, G.free f = s(a,b) := by
      obtain ⟨a,b⟩ := G.free f
      exact ⟨a,b,rfl⟩
    have ha : a ∈ G.free f := by rw [hab]; exact Sym2.mem_mk_left ..
    exact hn (part_unique hL hT (mem_edges.mp hf a ha) (mem_edges.mp hf' a ha))
  have hall : (parts G).biUnion (edges G) = univ := by
    apply eq_univ_of_forall
    intro f
    obtain ⟨a,b,hab⟩ : ∃ a b, G.free f = s(a,b) := by
      obtain ⟨a,b⟩ := G.free f
      exact ⟨a,b,rfl⟩
    obtain ⟨L,hL,ha⟩ := part_exists G a
    exact mem_biUnion.mpr ⟨L,hL,edge_mem_of_incident hL ha
      (by rw [hab]; exact Sym2.mem_mk_left ..)⟩
  have horder := card_biUnion (parts_pairwise G)
  rw [parts_cover,card_univ] at horder
  have hlabels := card_biUnion hp
  rw [hall,card_univ] at hlabels
  refine le_antisymm ?_ (part_order_le hK)
  by_contra! hlt
  have hc : (∑ L ∈ parts G, L.card) < ∑ L ∈ parts G, ((edges G L).card + 1) :=
    sum_lt_sum (fun _ hL => part_order_le hL) ⟨K,hK,hlt⟩
  simp only [id_eq] at horder
  rw [sum_add_distrib,← horder,← hlabels,sum_const,smul_eq_mul,mul_one] at hc
  omega

private theorem path_edges_subset (p : (graph G).Walk u v) :
    p.edges.toFinset ⊆ (edges G p.support.toFinset).image G.free := by
  rintro ⟨a,b⟩ he
  have he' := List.mem_toFinset.mp he
  obtain ⟨f,hf⟩ := p.adj_of_mem_edges he'
  refine mem_image.mpr ⟨f,mem_edges.mpr ?_,hf⟩
  rw [hf]
  intro w hw
  exact List.mem_toFinset.mpr (SimpleGraph.Walk.mem_support_of_mem_edges he' hw)

namespace PathForest

variable (h : PathForest G)
include h

/-- All vertices outside S contribute their full degree two if S
already contains the terminals of this component. -/
private theorem degree_on_support (hK : K ∈ parts G) (hs : S ⊆ K) (he : ends G K ⊆ S) :
    (∑ v ∈ S, degree G v) + 2 = 2 * S.card := by
  have ht : (∑ v ∈ K \ S, degree G v) = ∑ _v ∈ K \ S, 2 := by
    refine sum_congr rfl fun v hv => ?_
    have hn : v ∉ terminals G := fun h =>
      (mem_sdiff.mp hv).2 (he (mem_ends.mpr ⟨(mem_sdiff.mp hv).1,h⟩))
    rw [mem_terminals] at hn
    have := h.2 v
    omega
  rw [sum_const,smul_eq_mul] at ht
  have hc := h.1.degree_part hK
  rw [← sum_sdiff hs,ht] at hc
  have := card_sdiff_add_card_eq_card hs
  omega

private theorem covers (hK : K ∈ parts G) (he : ends G K = {u,v})
    {p : (graph G).Walk u v} (hp : p.IsPath) : p.support.toFinset = K := by
  have hu : u ∈ K := (mem_ends.mp (show u ∈ ends G K by rw [he]; simp)).1
  have hsub : p.support.toFinset ⊆ K := by
    intro w hw
    have hr := SimpleGraph.Walk.reachable_of_mem_support p.start_mem_support
      (List.mem_toFinset.mp hw)
    obtain ⟨L,hL,huL,hwL⟩ := (same_part_iff G _ _).mpr hr
    exact part_unique hL hK huL hu ▸ hwL
  have hs : ends G K ⊆ p.support.toFinset := by
    rw [he]
    exact insert_subset (List.mem_toFinset.mpr p.start_mem_support)
      (singleton_subset_iff.mpr (List.mem_toFinset.mpr p.end_mem_support))
  have hd := h.degree_on_support hK hsub hs
  rw [degree_sum,List.toFinset_card_of_nodup hp.support_nodup,p.length_support] at hd
  have hl := (card_le_card (path_edges_subset p)).trans card_image_le
  rw [List.toFinset_card_of_nodup hp.isTrail.edges_nodup,p.length_edges] at hl
  refine Subset.antisymm hsub (fun w hw => ?_)
  by_contra hn
  obtain ⟨f,hf,_⟩ := split_exits hK p.support.toFinset hu hw
    (List.mem_toFinset.mpr p.start_mem_support) hn
  have := card_pos.mpr (show (edgeCut G.free p.support.toFinset).Nonempty from ⟨f,hf⟩)
  omega

/-- The path includes every vertex and each free label exactly once.
A singleton component uses the length-zero path. -/
theorem path (hK : K ∈ parts G) :
    ∃ u v, ends G K = {u,v} ∧ ∃ p : (graph G).Walk u v, p.IsPath ∧
      p.support.toFinset = K ∧ p.edges.toFinset = (edges G K).image G.free ∧
      Set.InjOn G.free (edges G K) := by
  have hex : ∃ u v, ends G K = {u,v} := by
    have hc := h.ends_card hK
    split at hc
    · obtain ⟨u,hu⟩ := card_eq_one.mp hc
      exact ⟨u,u,by rw [hu,insert_eq_of_mem (mem_singleton_self _)]⟩
    · obtain ⟨u,v,_,he⟩ := card_eq_two.mp hc
      exact ⟨u,v,he⟩
  obtain ⟨u,v,he⟩ := hex
  have hu : u ∈ K := (mem_ends.mp (show u ∈ ends G K by rw [he]; simp)).1
  have hv : v ∈ K := (mem_ends.mp (show v ∈ ends G K by rw [he]; simp)).1
  obtain ⟨p,hp⟩ := ((same_part_iff G u v).mp ⟨K,hK,hu,hv⟩).exists_isPath
  have hs := h.covers hK he hp
  have hl := path_edges_subset p
  rw [hs] at hl
  have hc : p.edges.toFinset.card = (edges G K).card := by
    have hk := h.1 K hK
    have hv := congrArg Finset.card hs
    rw [List.toFinset_card_of_nodup hp.support_nodup,p.length_support] at hv
    rw [List.toFinset_card_of_nodup hp.isTrail.edges_nodup,p.length_edges]
    omega
  have hall := eq_of_subset_of_card_le hl (card_image_le.trans_eq hc.symm)
  exact ⟨u,v,he,p,hp,hs,hall,card_image_iff.mp (by rw [← hall,hc])⟩

/-- Every vertex of free degree one has exactly one other terminal
in its component. -/
theorem partner (hu : degree G u = 1) :
    ∃! v, v ∈ terminals G ∧ u ≠ v ∧ (graph G).Reachable u v := by
  obtain ⟨K,hK,huK⟩ := part_exists G u
  have hn : K.card ≠ 1 := fun h1 => by
    have := h.1.singleton_degree hK h1 huK
    omega
  have hc := h.ends_card hK
  rw [ite_eq_right hn] at hc
  have huT : u ∈ terminals G := mem_terminals.mpr hu.le
  obtain ⟨v,hv,hv'⟩ := exists_mem_notMem_of_card_lt_card
    (show ({u} : Finset V).card < (ends G K).card by rw [hc,card_singleton]; decide)
  have huv := (ne_of_mem_of_not_mem (mem_singleton_self u) hv')
  have hvT := (mem_ends.mp hv).2
  have hr := (same_part_iff G u v).mp ⟨K,hK,huK,(mem_ends.mp hv).1⟩
  refine ⟨v,⟨hvT,huv,hr⟩,?_⟩
  rintro w ⟨hwT,huw,hr'⟩
  exact unique_terminal G h.1 h.2 huT hwT hvT huw huv hr' hr

end PathForest

end MAP.Forest
