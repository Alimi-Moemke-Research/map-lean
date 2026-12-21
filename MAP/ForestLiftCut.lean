/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.ForestLiftCore
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Cut projection after suppressing path interiors

A shore of the compressed graph lifts by including each whole component
whose terminals all belong to the shore. In a split component, only
selected terminals are included. Every crossing free edge of this cut
therefore meets a selected terminal of degree one.
-/

@[expose] public section
namespace MAP.Forest.Compression

open Finset Cslib.Multigraph Cslib.WeightedCut MAP.Contraction

variable {V F E W F' E' : Type} [Fintype V] [Fintype F] [DecidableEq V]
    {G : Network V F E} {H : Network W F' E'} {π : W ↪ V} {ι : E' ↪ E}
    (h : Compression G H π ι)

include h in
theorem terminal (a : W) : π a ∈ terminals G :=
  (h.vertices _).mp ⟨a,rfl⟩

def expand (G : Network V F E) (π : W ↪ V) (A : Finset W) : Finset V :=
  univ.filter (fun v => v ∈ A.map π ∨ ∃ K ∈ parts G, v ∈ K ∧ ends G K ⊆ A.map π)

theorem mem_expand {v : V} {A : Finset W} :
    v ∈ expand G π A ↔ v ∈ A.map π ∨ ∃ K ∈ parts G, v ∈ K ∧ ends G K ⊆ A.map π :=
  mem_filter.trans (and_iff_right (mem_univ _))

include h

theorem mem_expand_iff {a : W} {A : Finset W} : π a ∈ expand G π A ↔ a ∈ A := by
  rw [mem_expand,mem_map']
  constructor
  · rintro (ha|⟨K,_,ha,hK⟩)
    · exact ha
    · exact (mem_map' π).mp (hK (mem_inter.mpr ⟨ha,h.terminal _⟩))
  · exact Or.inl

variable [Fintype W]

theorem expand_nontrivial {A : Finset W} (hA : IsNonTrivialCut A) :
    IsNonTrivialCut (expand G π A) := by
  obtain ⟨a,ha⟩ := hA.1
  refine ⟨⟨π a,h.mem_expand_iff.mpr ha⟩,fun he => hA.2 (eq_univ_of_forall ?_)⟩
  exact fun b => h.mem_expand_iff.mp (he.symm ▸ mem_univ (π b))


theorem lift_expand (A : Finset W) : lift π (expand G π A) = A := by
  ext a
  exact (mem_lift π).trans h.mem_expand_iff

variable [Fintype F'] [DecidableEq W]

private theorem free_witness {A : Finset W} {f : F}
    (hf : f ∈ edgeCut G.free (expand G π A)) :
    ∃ r : ↥(edgeCut H.free A), ∃ a ∈ A, ∃ b ∉ A, H.free r.val = s(a,b) ∧ π a ∈ G.free f := by
  obtain ⟨x,hx,y,hy,he⟩ := mem_edgeCut.mp hf
  have hn := mem_compl.mp hy
  obtain ⟨K,hK,hxK⟩ := part_exists G x
  have hyK := part_closed hK hxK he
  have hnot : ¬ ends G K ⊆ A.map π :=
    fun hsub => hn (mem_expand.mpr (.inr ⟨K,hK,hyK,hsub⟩))
  have hx' : x ∈ A.map π := by
    rcases mem_expand.mp hx with hx'|⟨L,hL,hxL,hs⟩
    · exact hx'
    · exact (hnot ((part_unique hL hK hxL hxK) ▸ hs)).elim
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hx'
  obtain ⟨v,hv,hv'⟩ := not_subset.mp hnot
  obtain ⟨hvK,hvT⟩ := mem_inter.mp hv
  obtain ⟨b,rfl⟩ := (h.vertices v).mpr hvT
  have hb : b ∉ A := fun hb => hv' ((mem_map' π).mpr hb)
  have hne : a ≠ b := fun he => hb (he ▸ ha)
  obtain ⟨r,hr⟩ := (h.pairs a b hne).mpr ⟨K,hK,hxK,hvK⟩
  refine ⟨⟨r,mem_edgeCut.mpr ⟨a,ha,b,mem_compl.mpr hb,hr⟩⟩,a,ha,b,hb,hr,?_⟩
  rw [he]
  exact Sym2.mem_mk_left _ _

theorem free_expand_le (A : Finset W) :
    (edgeCut G.free (expand G π A)).card ≤ (edgeCut H.free A).card := by
  choose r hr using fun f : ↥(edgeCut G.free (expand G π A)) => h.free_witness f.property
  refine card_le_card_of_injective (f := r) ?_
  intro f g hfg
  obtain ⟨a,ha,b,hb,hf,haf⟩ := hr f
  obtain ⟨c,hc,d,hd,hg,hcg⟩ := hr g
  rw [hfg,hg,Sym2.eq_iff] at hf
  have hca : c = a := hf.resolve_right (fun hs => hb (hs.1 ▸ hc)) |>.1
  subst c
  have hdeg : (incidence G.free (π a)).card ≤ 1 := (mem_filter.mp (h.terminal a)).2
  exact Subtype.ext (card_le_one.mp hdeg _
    (mem_incidence.mpr ⟨haf,G.free_loopless _⟩) _ (mem_incidence.mpr ⟨hcg,G.free_loopless _⟩))

variable [Fintype E] [Fintype E']

omit [Fintype F'] in
theorem paid_cut_iff (S : Finset V) (e : E') :
    e ∈ edgeCut H.paid (lift π S) ↔ ι e ∈ edgeCut G.paid S := by
  rw [mem_cut_lift]
  simp only [mem_edgeCut,Function.comp_apply,h.links]

omit [Fintype F'] in
theorem paid_cut_map [DecidableEq E] [DecidableEq E'] (S : Finset V) (P : Finset E') :
    (edgeCut H.paid (lift π S) ∩ P).map ι = edgeCut G.paid S ∩ P.map ι := by
  ext e
  constructor
  · intro he
    obtain ⟨d,hd,rfl⟩ := mem_map.mp he
    have hm := mem_inter.mp hd
    exact mem_inter.mpr ⟨(h.paid_cut_iff S d).mp hm.1,(mem_map' ι).mpr hm.2⟩
  · intro he
    obtain ⟨he,hP⟩ := mem_inter.mp he
    obtain ⟨d,hd,rfl⟩ := mem_map.mp hP
    exact mem_map.mpr ⟨d,mem_inter.mpr ⟨(h.paid_cut_iff S d).mpr he,hd⟩,rfl⟩

omit [Fintype F'] in
theorem paid_cut_sum {x : E → ℝ} (h0 : ∀ e, 0 ≤ x e)
    (hc : ∀ e, 0 < x e → ∃ d, ι d = e) (S : Finset V) :
    (∑ e ∈ edgeCut H.paid (lift π S), x (ι e)) = ∑ e ∈ edgeCut G.paid S, x e := by
  rw [← sum_map]
  apply sum_subset
  · intro e he
    obtain ⟨d,hd,rfl⟩ := mem_map.mp he
    exact (h.paid_cut_iff S d).mp hd
  · intro e he hn
    refine le_antisymm (le_of_not_gt fun hp => ?_) (h0 _)
    obtain ⟨d,rfl⟩ := hc e hp
    exact hn ((mem_map' ι).mpr ((h.paid_cut_iff S d).mpr he))

theorem lpFeasible_of_support {x : E → ℝ} (hx : G.LPFeasible x)
    (hc : ∀ e, 0 < x e → ∃ d, ι d = e) : H.LPFeasible (fun e => x (ι e)) := by
  refine ⟨fun e => hx.1 _,fun A hA => ?_⟩
  have hc' := hx.2 _ (h.expand_nontrivial hA)
  have he := h.paid_cut_sum (fun e => (hx.1 e).1) hc (expand G π A)
  rw [h.lift_expand] at he
  rw [he]
  exact hc'.trans (add_le_add_left (by exact_mod_cast h.free_expand_le A) _)

end MAP.Forest.Compression
