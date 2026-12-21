/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.ForestProjection
public import MAP.ForestScatter
public import MAP.ToughGraph
public import MAP.ContactBlock

/-!
# Feasibility and toughness after suppressing the interiors

The full network and its block quotient both inherit the component bound.
For feasibility we also apply the suppression bound before contracting any
vertices, so that a terminal cut can be expanded along each path.
-/

@[expose] public section
namespace MAP.Forest

open Finset Cslib.Multigraph MAP.ForestToughness

variable {V F E W F' E' : Type} [Fintype V] [Fintype F] [DecidableEq V]
    [Fintype E] {G : Network V F E} {x : E → ℝ}

theorem IsForest.pathForest_below_half (h : IsForest G)
    (n : 2 ≤ Fintype.card V) (hx : G.LPFeasible x)
    (ht : ∑ e, x e < (Fintype.card V : ℝ) - Fintype.card F + 1/2) :
    PathForest G := by
  refine ⟨h, fun v => ?_⟩
  simpa only [degree, singleton_cut G.free G.free_loopless] using degree_le_two G x n hx ht v

theorem retained_feasible [DecidableEq E] (n : 2 ≤ Fintype.card V) (hx : G.LPFeasible x)
    (ht : ∑ e, x e < (Fintype.card V : ℝ) - Fintype.card F + 1/2) :
    G.Feasible (avoiding G (interiors G)) := by
  have hc : ConnectedFibers G id := by
    intro w T hT hn
    obtain ⟨v,hv⟩ := hn
    exfalso
    apply hT.2
    intro u hu
    have e : v = u := (mem_fiber.mp (hT.1 hv)).trans (mem_fiber.mp hu).symm
    rwa [← e]
  simpa only [Network.Feasible, Sym2.map_id, Function.id_comp] using
    (suppression G x id n hx ht Function.surjective_id hc).2.1

namespace Compression

variable [DecidableEq E] {H : Network W F' E'} {π : W ↪ V} {ι : E' ↪ E}
    (h : Compression G H π ι)

include h

theorem retained [Fintype E'] (hf : PathForest G) :
    (univ : Finset E').map ι = avoiding G (interiors G) := by
  have htv (v) : v ∈ terminals G ↔ v ∉ interiors G := by
    have := hf.2 v
    simp only [mem_terminals, ForestToughness.interiors, mem_filter, mem_univ,
      true_and, singleton_cut G.free G.free_loopless]
    change degree G v ≤ 1 ↔ degree G v ≠ 2
    omega
  ext e
  rw [mem_map,mem_avoiding]
  constructor
  · rintro ⟨d,_,rfl⟩ v hv he
    rw [singleton_cut G.paid G.paid_loopless, mem_incidence, ← h.links, Sym2.mem_map] at he
    obtain ⟨⟨a,_,rfl⟩,_⟩ := he
    exact (htv _).mp (h.terminal a) hv
  · intro he
    have het : ∀ v ∈ G.paid e, v ∈ terminals G := by
      intro v hv
      apply (htv _).mpr
      intro hv'
      apply he v hv'
      rw [singleton_cut G.paid G.paid_loopless]
      exact mem_incidence.mpr ⟨hv,G.paid_loopless e⟩
    obtain ⟨d,hd⟩ := h.paid e het
    exact ⟨d,mem_univ _,hd⟩

variable [Fintype W] [Fintype F'] [Fintype E'] [DecidableEq W]

theorem instance_below_half [DecidableEq E'] (hf : PathForest G)
    (n : 2 ≤ Fintype.card V) (hx : G.LPFeasible x)
    (ht : ∑ e, x e < (Fintype.card V : ℝ) - Fintype.card F + 1/2) :
    H.IsInstance := by
  refine ⟨h.order hf n, h.freeMatching hf, fun A hA => ?_⟩
  have hi := retained_feasible n hx ht _ (h.expand_nontrivial hA)
  rw [← h.retained hf, ← h.paid_cut_map, h.lift_expand, card_map] at hi
  exact hi.trans (Nat.add_le_add (h.free_expand_le A) (Nat.le_refl _))

variable {q : V → W} (hq : Retraction G π q)
include hq

omit [Fintype W] [Fintype F'] [DecidableEq W] in
theorem projected_link (hf : PathForest G) {e : E} (he : e ∈ avoiding G (interiors G)) :
    ∃ d, Sym2.map q (G.paid e) = H.paid d := by
  rw [← h.retained hf] at he
  obtain ⟨d,_,rfl⟩ := mem_map.mp he
  refine ⟨d,?_⟩
  rw [← h.links, Sym2.map_map, show q ∘ π = id from funext hq.left, Sym2.map_id, id_eq]

omit [Fintype W] [Fintype F'] [DecidableEq W] in
theorem projected_full (hf : PathForest G) :
    projected G q (avoiding G (interiors G)) ≤ H.fullGraph := by
  rintro a b ⟨hab, ⟨f,he⟩ | ⟨e,he,hp⟩⟩
  · apply H.fullGraph_adj_iff.mpr
    left
    apply (h.pairs _ _ hab).mpr
    obtain ⟨u,v,huv⟩ : ∃ u v, G.free f = s(u,v) := by
      obtain ⟨u,v⟩ := G.free f
      exact ⟨u,v,rfl⟩
    obtain ⟨K,hK,hu⟩ := part_exists G u
    have hv := part_closed hK hu huv
    rw [huv, Sym2.map_mk, Sym2.eq_iff] at he
    rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨K,hK,hq.part K hK u hu,hq.part K hK v hv⟩
    · exact ⟨K,hK,hq.part K hK v hv,hq.part K hK u hu⟩
  · obtain ⟨d,hd⟩ := h.projected_link hq hf he
    exact H.fullGraph_adj_iff.mpr (.inr ⟨d, hd.symm.trans hp⟩)

omit [Fintype W] in
theorem projected_blocks (hm : H.FreeMatching) (hf : PathForest G) :
    projected G (H.blockOf hm ∘ q) (avoiding G (interiors G)) ≤ H.blockGraph hm := by
  rintro a b ⟨hab, ⟨f,he⟩ | ⟨e,he,hp⟩⟩
  · obtain ⟨u,v,huv⟩ : ∃ u v, G.free f = s(u,v) := by
      obtain ⟨u,v⟩ := G.free f
      exact ⟨u,v,rfl⟩
    obtain ⟨K,hK,hu⟩ := part_exists G u
    have hv := part_closed hK hu huv
    have eq : H.blockOf hm (q v) = H.blockOf hm (q u) := by
      by_cases hne : q v = q u
      · rw [hne]
      exact (H.same_block_iff hm hne).mpr
        ((h.pairs _ _ hne).mpr ⟨K,hK,hq.part K hK v hv,hq.part K hK u hu⟩)
    rw [huv, Sym2.map_mk, Function.comp_apply, Function.comp_apply, eq, Sym2.eq_iff] at he
    rcases he with ⟨e₁,e₂⟩ | ⟨e₂,e₁⟩ <;> exact (hab (e₁.symm.trans e₂)).elim
  · obtain ⟨d,hd⟩ := h.projected_link hq hf he
    apply (Endpoint.blockGraph_adj_iff H hm).mpr
    exact ⟨hab,d,by rw [← hd, Sym2.map_map, hp]⟩

theorem tough_below_half [DecidableEq F'] (hm : H.FreeMatching) (hf : PathForest G)
    (n : 2 ≤ Fintype.card V) (hx : G.LPFeasible x)
    (ht : ∑ e, x e < (Fintype.card V : ℝ) - Fintype.card F + 1/2) :
    (∃ J ≤ H.fullGraph, Scattering J) ∧ Matching.Tough (H.blockGraph hm) := by
  have hs : Scattering (projected G (H.blockOf hm ∘ q) (avoiding G (interiors G))) :=
    (suppression G x (H.blockOf hm ∘ q) n hx ht
      ((H.blockOf_surjective hm).comp hq.left.surjective) (h.connected_blocks hq hm)).2.2
  exact ⟨⟨_,h.projected_full hq hf,
      (suppression G x q n hx ht hq.left.surjective (h.connected_retraction hq hf)).2.2⟩,
    hs.tough (h.projected_blocks hq hm hf)⟩

end Compression
end MAP.Forest
