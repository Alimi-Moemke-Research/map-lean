/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.ForestLift
public import MAP.ForestToughness

/-!
# Projections of a free path forest

Retain every terminal and every paid label between terminals. Map the
interior of each free path to one of its terminals. Both this map and
its composition with the block map have connected free fibers.
-/

@[expose] public section
namespace MAP.Forest

open Finset Cslib.Multigraph MAP.ForestToughness

variable {V F E W F' E' : Type} [Fintype V] [Fintype F] [DecidableEq V]

/-- A terminal compression with a distinct label for every retained paid edge. -/
theorem compression_exists [Fintype E] (G : Network V F E) :
    ∃ (W F' E' : Type) (_ : Fintype W) (_ : Fintype F') (_ : Fintype E')
      (H : Network W F' E') (π : W ↪ V) (ι : E' ↪ E), Compression G H π ι := by
  classical
  let W := ↥(terminals G)
  let π : W ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let F' := {s : Sym2 W // ¬s.IsDiag ∧ ∃ K ∈ parts G, ∀ w ∈ s, π w ∈ K}
  let E' := {e : E // ∃ y : Sym2 W, Sym2.map π y = G.paid e}
  let ι : E' ↪ E := ⟨Subtype.val, Subtype.val_injective⟩
  choose p hp using fun e : E' => e.property
  let H : Network W F' E' :=
    { free := Subtype.val
      paid := p
      free_loopless := fun f => f.property.1
      paid_loopless := by
        intro e hed
        apply G.paid_loopless e.val
        rw [← hp]
        obtain ⟨a,b,he⟩ : ∃ a b, p e = s(a,b) := by
          obtain ⟨a,b⟩ := p e
          exact ⟨a,b,rfl⟩
        rw [he, Sym2.mk_isDiag_iff] at hed
        rw [he, Sym2.map_mk, Sym2.mk_isDiag_iff, hed] }
  refine ⟨W, F', E', inferInstance, inferInstance, inferInstance, H, π, ι,
    ?_, hp, ?_, Subtype.val_injective, ?_⟩
  · intro v
    exact ⟨fun ⟨a, ha⟩ => ha ▸ a.property, fun hv => ⟨⟨v,hv⟩, rfl⟩⟩
  · intro e he
    obtain ⟨a,b,hab⟩ : ∃ a b, G.paid e = s(a,b) := by
      obtain ⟨a,b⟩ := G.paid e
      exact ⟨a,b,rfl⟩
    rw [hab] at he
    let x : W := ⟨a,he _ (Sym2.mem_mk_left ..)⟩
    let y : W := ⟨b,he _ (Sym2.mem_mk_right ..)⟩
    exact ⟨⟨e, s(x,y), hab.symm⟩, rfl⟩
  · intro a b hab
    constructor
    · rintro ⟨f, hf⟩
      obtain ⟨K,hK,h⟩ := f.property.2
      change f.val = _ at hf
      rw [hf] at h
      exact ⟨K,hK,h _ (Sym2.mem_mk_left ..),h _ (Sym2.mem_mk_right ..)⟩
    · rintro ⟨K,hK,ha,hb⟩
      refine ⟨⟨s(a,b), mt Sym2.mk_isDiag_iff.mp hab, K,hK,?_⟩,rfl⟩
      intro c hc
      rcases Sym2.mem_iff.mp hc with rfl | rfl <;> assumption

namespace Compression

variable {G : Network V F E} {H : Network W F' E'} {π : W ↪ V} {ι : E' ↪ E}
    (h : Compression G H π ι)

structure Retraction (G : Network V F E) (π : W ↪ V) (q : V → W) : Prop where
  left : Function.LeftInverse q π
  part : ∀ K ∈ parts G, ∀ v ∈ K, π (q v) ∈ K
  interiors : ∀ K ∈ parts G, ∀ u ∈ K, ∀ v ∈ K,
    u ∉ terminals G → v ∉ terminals G → q u = q v

include h in
theorem retraction (hf : PathForest G) : ∃ q, Retraction G π q := by
  choose C hC hvC using part_exists G
  have hex (K : ↥(parts G)) : ∃ a, π a ∈ K.val := by
    obtain ⟨v, hv⟩ := hf.ends_nonempty K.property
    obtain ⟨hvK,hvT⟩ := mem_ends.mp hv
    obtain ⟨a,rfl⟩ := (h.vertices v).mpr hvT
    exact ⟨a,hvK⟩
  choose d hd using hex
  choose i hi using fun v : ↥(terminals G) => (h.vertices v.val).mpr v.property
  let q (v : V) := if hv : v ∈ terminals G then i ⟨v,hv⟩ else d ⟨C v,hC v⟩
  refine ⟨q, ?_, ?_, ?_⟩
  · intro a
    unfold q
    rw [dite_eq_left (h.terminal a)]
    exact π.injective (hi _)
  · intro K hK v hv
    unfold q
    split
    · rw [hi]
      exact hv
    · rw [part_unique hK (hC v) hv (hvC v)]
      exact hd _
  · intro K hK u hu v hv hut hvt
    unfold q
    rw [dite_eq_right hut, dite_eq_right hvt]
    exact congrArg d (Subtype.ext ((part_unique (hC u) hK (hvC u) hu).trans
      (part_unique hK (hC v) hv (hvC v))))

variable [DecidableEq W] {q : V → W} (hq : Retraction G π q)

include h hq in
/-- A nonempty proper subset of a fiber must have a free edge to its complement
in the fiber. Otherwise both shores would need a free edge to the same omitted
terminal, whose degree is at most one. -/
theorem connected_retraction (hf : PathForest G) : ConnectedFibers G q := by
  intro a T hT hn
  obtain ⟨K,hK,ha⟩ := part_exists G (π a)
  have sub : fiber q a ⊆ K := by
    intro v hv
    obtain ⟨L,hL,hvL⟩ := part_exists G v
    have haL := hq.part L hL v hvL
    rw [mem_fiber.mp hv] at haL
    rwa [part_unique hK hL ha haL]
  obtain ⟨x,hx⟩ := hn
  obtain ⟨y,hy,hy'⟩ := not_subset.mp hT.2
  have hx' := hT.1 hx
  have interior : ∃ v ∈ fiber q a, v ∉ terminals G := by
    by_contra! hnone
    have eq (v) (hv : v ∈ fiber q a) : v = π a := by
      obtain ⟨b,rfl⟩ := (h.vertices v).mpr (hnone v hv)
      exact congrArg π ((hq.left b).symm.trans (mem_fiber.mp hv))
    exact hy' ((eq x hx').trans (eq y hy).symm ▸ hx)
  obtain ⟨z,hz,hzt⟩ := interior
  have outside (v) (hv : v ∈ K) (hnv : v ∉ fiber q a) :
      v ∈ terminals G ∧ π a ≠ v := by
    refine ⟨?_,fun he => hnv (he ▸ mem_fiber.mpr (hq.left a))⟩
    by_contra ht
    exact hnv (mem_fiber.mpr ((hq.interiors K hK v hv z (sub hz) ht hzt).trans
      (mem_fiber.mp hz)))
  let R := fiber q a \ T
  have hyR : y ∈ R := mem_sdiff.mpr ⟨hy,hy'⟩
  have hxR : x ∉ R := fun hxr => (mem_sdiff.mp hxr).2 hx
  obtain ⟨f,hfT,hfK⟩ := split_exits hK T (sub hx') (sub hy) hx hy'
  obtain ⟨u,hu,v,hv,he⟩ := mem_edgeCut.mp hfT
  by_cases hv' : v ∈ fiber q a
  · exact ⟨f,v,hv',mem_compl.mp hv,u,hu,he.trans Sym2.eq_swap⟩
  obtain ⟨g,hgR,hgK⟩ := split_exits hK R (sub hy) (sub hx') hyR hxR
  obtain ⟨b,hb,c,hc,he'⟩ := mem_edgeCut.mp hgR
  obtain ⟨hb',hbT⟩ := mem_sdiff.mp hb
  by_cases hc' : c ∈ fiber q a
  · have hcT : c ∈ T := by
      by_contra hn'
      exact mem_compl.mp hc (mem_sdiff.mpr ⟨hc',hn'⟩)
    exact ⟨g,b,hb',hbT,c,hcT,he'⟩
  have hvf : v ∈ G.free f := by rw [he]; exact Sym2.mem_mk_right ..
  have hcg : c ∈ G.free g := by rw [he']; exact Sym2.mem_mk_right ..
  have hvK := mem_edges.mp hfK v hvf
  have hcK := mem_edges.mp hgK c hcg
  obtain ⟨hvt,hav⟩ := outside _ hvK hv'
  obtain ⟨hct,hac⟩ := outside _ hcK hc'
  have heq := unique_terminal G hf.1 hf.2 (h.terminal a) hvt hct hav hac
    ((same_part_iff G _ _).mp ⟨K,hK,ha,hvK⟩)
    ((same_part_iff G _ _).mp ⟨K,hK,ha,hcK⟩)
  subst c
  have hfg := card_le_one.mp (mem_terminals.mp hvt) f
    (mem_incidence.mpr ⟨hvf,G.free_loopless _⟩) g
    (mem_incidence.mpr ⟨hcg,G.free_loopless _⟩)
  subst g
  rcases Sym2.eq_iff.mp (he.symm.trans he') with ⟨rfl,_⟩ | ⟨rfl,_⟩
  · exact (hbT hu).elim
  · exact (hv' (hT.1 hu)).elim


variable [Fintype F'] [DecidableEq F'] (hm : H.FreeMatching)

include h hq in
theorem block_fiber {K : Finset V} (hK : K ∈ parts G) {u : V} (hu : u ∈ K) :
    fiber (H.blockOf hm ∘ q) (H.blockOf hm (q u)) = K := by
  ext v
  rw [mem_fiber, Function.comp_apply]
  have hu' := hq.part K hK u hu
  constructor
  · intro he
    have hv' : π (q v) ∈ K := by
      by_cases hne : q v = q u
      · rwa [hne]
      obtain ⟨L,hL,hvL,huL⟩ :=
        (h.pairs _ _ hne).mp ((H.same_block_iff hm hne).mp he)
      rwa [part_unique hK hL hu' huL]
    obtain ⟨L,hL,hvL⟩ := part_exists G v
    rwa [part_unique hK hL hv' (hq.part L hL v hvL)]
  · intro hv
    by_cases hne : q v = q u
    · rw [hne]
    exact (H.same_block_iff hm hne).mpr
      ((h.pairs _ _ hne).mpr ⟨K,hK,hq.part K hK v hv,hu'⟩)

include h hq in
theorem connected_blocks : ConnectedFibers G (H.blockOf hm ∘ q) := by
  intro b
  obtain ⟨u,rfl⟩ := ((H.blockOf_surjective hm).comp hq.left.surjective) b
  obtain ⟨K,hK,hu⟩ := part_exists G u
  rw [Function.comp_apply, h.block_fiber hq hm hK hu]
  intro T hT hn
  obtain ⟨x,hx⟩ := hn
  obtain ⟨y,hy,hy'⟩ := not_subset.mp hT.2
  obtain ⟨f,hfT,hfK⟩ := split_exits hK T (hT.1 hx) hy hx hy'
  obtain ⟨v,hv,w,hw,he⟩ := mem_edgeCut.mp hfT
  exact ⟨f,w,mem_edges.mp hfK w (by rw [he]; exact Sym2.mem_mk_right ..),
    mem_compl.mp hw,v,hv,he.trans Sym2.eq_swap⟩

include h hq hm in
theorem blocks_card [Fintype W] : Fintype.card H.Block = (parts G).card := by
  let p := H.blockOf hm ∘ q
  have sur : Function.Surjective p := (H.blockOf_surjective hm).comp hq.left.surjective
  have hp (b) : fiber p b ∈ parts G := by
    obtain ⟨u,rfl⟩ := sur b
    obtain ⟨K,hK,hu⟩ := part_exists G u
    exact (h.block_fiber hq hm hK hu).symm ▸ hK
  let f : H.Block → ↥(parts G) := fun b => ⟨fiber p b, hp b⟩
  have bij : Function.Bijective f := by
    constructor
    · intro a b heq
      obtain ⟨u,hu⟩ := sur a
      have he : fiber p a = fiber p b := congrArg Subtype.val heq
      exact hu.symm.trans (mem_fiber.mp (he ▸ mem_fiber.mpr hu))
    · intro K
      obtain ⟨u,hu⟩ := part_nonempty K.property
      exact ⟨p u, Subtype.ext (h.block_fiber hq hm K.property hu)⟩
  exact (Fintype.card_congr (Equiv.ofBijective f bij)).trans (Fintype.card_coe _)

end Compression
end MAP.Forest
