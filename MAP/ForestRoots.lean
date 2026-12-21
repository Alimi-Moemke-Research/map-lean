/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.ForestPeel
public import MAP.Contraction

/-!
# Keeping one free label per nonsingleton component

Choose a terminal in each component and contract all the remaining
vertices of that component to one vertex. This leaves a matching.
-/

@[expose] public section
namespace MAP.Forest

open Finset Cslib.Multigraph MAP.Contraction

variable {V F E W : Type} [Fintype V] [Fintype F] [DecidableEq V]
    {G : Network V F E} {q : V → W}

structure RootMap (G : Network V F E) (q : V → W) : Prop where
  surjective : Function.Surjective q
  same : ∀ u v, q u = q v → ∃ K ∈ parts G, u ∈ K ∧ v ∈ K
  root : ∀ K ∈ parts G, ∃ a ∈ K, a ∈ terminals G ∧
    ∀ u ∈ K, ∀ v ∈ K, q u = q v ↔ (u = a ↔ v = a)

theorem IsForest.rootMap (h : IsForest G) :
    ∃ (W : Type) (_ : Fintype W) (q : V → W), RootMap G q := by
  classical
  choose C hC hvC using part_exists G
  choose r hr ht using fun K : ↥(parts G) => h.has_terminal K.property
  let p (v : V) := (C v, decide (v = r ⟨C v,hC v⟩))
  let q := Set.rangeFactorization p
  have eq (u v) : q u = q v ↔ p u = p v := Subtype.ext_iff
  refine ⟨↥(Set.range p), inferInstance, q, Set.rangeFactorization_surjective, ?_, ?_⟩
  · intro u v he
    have hc : C u = C v := congrArg Prod.fst ((eq u v).mp he)
    exact ⟨C u,hC u,hvC u,hc.symm ▸ hvC v⟩
  · intro K hK
    refine ⟨_,hr ⟨K,hK⟩,ht _,?_⟩
    intro u hu v hv
    have he (w) (hw : w ∈ K) : p w = (K,decide (w = r ⟨K,hK⟩)) := by
      have ha := part_unique (hC w) hK (hvC w) hw
      unfold p
      simp only [ha]
    rw [eq,he u hu,he v hv]
    simp

namespace RootMap

variable (hq : RootMap G q)

include hq in
theorem order [Fintype W] (n : 2 ≤ Fintype.card V) : 2 ≤ Fintype.card W := by
  by_contra! hsmall
  have hall := Fintype.card_le_one_iff.mp (show Fintype.card W ≤ 1 by omega)
  obtain ⟨u,v,hne⟩ := Fintype.one_lt_card_iff.mp n
  obtain ⟨K,hK,hu,hv⟩ := hq.same u v (hall _ _)
  obtain ⟨a,ha,_,he⟩ := hq.root K hK
  exact hne (((he _ hu _ ha).mp (hall _ _)).mpr rfl |>.trans
    (((he _ hv _ ha).mp (hall _ _)).mpr rfl).symm)

variable [DecidableEq W]

def dropped (G : Network V F E) (q : V → W) : Finset F :=
  univ.filter fun f => ((G.free f).map q).IsDiag

omit [Fintype V] [DecidableEq V] in
@[simp] theorem mem_dropped {f : F} :
    f ∈ dropped G q ↔ ((G.free f).map q).IsDiag := by simp [dropped]

private theorem at_root {f : F} {K : Finset V} {a : V}
    (hs : ∀ u ∈ K, ∀ v ∈ K, q u = q v ↔ (u = a ↔ v = a))
    (hf : f ∈ edges G K) (hn : f ∉ dropped G q) : a ∈ G.free f := by
  obtain ⟨u,v,he⟩ : ∃ u v, G.free f = s(u,v) := by
    obtain ⟨u,v⟩ := G.free f
    exact ⟨u,v,rfl⟩
  have hu := mem_edges.mp hf u (by rw [he]; exact Sym2.mem_mk_left ..)
  have hv := mem_edges.mp hf v (by rw [he]; exact Sym2.mem_mk_right ..)
  rw [mem_dropped,he,Sym2.map_mk,Sym2.mk_isDiag_iff,hs u hu v hv] at hn
  rw [he,Sym2.mem_iff]
  grind

include hq in
theorem one_kept : OneKept G (dropped G q) := by
  intro K hK f hf g hg hn hm
  obtain ⟨a,_,hat,hs⟩ := hq.root _ hK
  exact card_le_one.mp (mem_terminals.mp hat) f
    (mem_incidence.mpr ⟨at_root hs hf hn,G.free_loopless _⟩) g
    (mem_incidence.mpr ⟨at_root hs hg hm,G.free_loopless _⟩)

include hq in
theorem matching : (G.contract q).FreeMatching := by
  intro w
  apply card_le_one.mpr
  intro f hf g hg
  obtain ⟨u,hu,hu'⟩ := Sym2.mem_map.mp (mem_incidence.mp hf).1
  obtain ⟨v,hv,hv'⟩ := Sym2.mem_map.mp (mem_incidence.mp hg).1
  obtain ⟨K,hK,huK,hvK⟩ := hq.same u v (hu'.trans hv'.symm)
  exact Subtype.ext (hq.one_kept _ hK _ (edge_mem_of_incident hK huK hu)
    _ (edge_mem_of_incident hK hvK hv) (mt mem_dropped.mp f.property)
    (mt mem_dropped.mp g.property))

private theorem exit_root {K S : Finset V} {a u v : V} (hK : K ∈ parts G)
    (hs : ∀ u ∈ K, ∀ v ∈ K, q u = q v ↔ (u = a ↔ v = a))
    (hu : u ∈ K) (hv : v ∈ K) (huS : u ∈ S) (hvS : v ∉ S) (hne : u ≠ a)
    (hok : ∀ f ∈ edgeCut G.free S, f ∉ dropped G q) :
    ∃ f, a ∈ G.free f ∧ ∃ x ∈ S, G.free f = s(x,a) := by
  obtain ⟨f,hf,hfK⟩ := split_exits hK (S.erase a) hu hv (mem_erase.mpr ⟨hne,huS⟩)
    (fun h => hvS (mem_erase.mp h).2)
  obtain ⟨x,hx,y,hy,he⟩ := mem_edgeCut.mp hf
  obtain ⟨hxa,hxS⟩ := mem_erase.mp hx
  have heq : y = a := by
    by_contra hn
    have hn' : y ∉ S := fun h => mem_compl.mp hy (mem_erase.mpr ⟨hn,h⟩)
    have hnf := hok f (mem_edgeCut.mpr ⟨x,hxS,y,mem_compl.mpr hn',he⟩)
    have := at_root hs hfK hnf
    rw [he,Sym2.mem_iff] at this
    exact (this.elim hxa.symm (Ne.symm hn))
  subst y
  exact ⟨f,by rw [he]; exact Sym2.mem_mk_right ..,x,hxS,he⟩

include hq in
theorem saturated (S : Finset V) (hok : ∀ f ∈ edgeCut G.free S, f ∉ dropped G q) :
    lift q (S.image q) = S := by
  ext v
  rw [mem_lift,mem_image]
  refine ⟨?_,fun hv => ⟨v,hv,rfl⟩⟩
  rintro ⟨u,hu,he⟩
  by_contra hv
  obtain ⟨K,hK,huK,hvK⟩ := hq.same u v he
  obtain ⟨a,ha,hat,hs⟩ := hq.root K hK
  have hiff := (hs u huK v hvK).mp he
  have hne : u ≠ a := fun e => hv ((e.trans (hiff.mp e).symm) ▸ hu)
  obtain ⟨f,hfa,x,hx,hfx⟩ := exit_root hK hs huK hvK hu hv hne hok
  have hok' : ∀ f ∈ edgeCut G.free Sᶜ, f ∉ dropped G q := by
    intro f hf
    obtain ⟨x,hx,y,hy,he⟩ := mem_edgeCut.mp hf
    rw [compl_compl] at hy
    exact hok f (mem_edgeCut.mpr ⟨y,hy,x,hx,he.trans Sym2.eq_swap⟩)
  obtain ⟨g,hga,y,hy,hgy⟩ := exit_root hK hs hvK huK (mem_compl.mpr hv)
    (fun h => mem_compl.mp h hu) (mt hiff.mpr hne) hok'
  have eq := card_le_one.mp (mem_terminals.mp hat) f
    (mem_incidence.mpr ⟨hfa,G.free_loopless _⟩) g (mem_incidence.mpr ⟨hga,G.free_loopless _⟩)
  subst g
  have hxy : x = y := by
    rcases Sym2.eq_iff.mp (hfx.symm.trans hgy) with ⟨h,_⟩ | ⟨h,h'⟩
    · exact h
    · exact h.trans h'
  exact mem_compl.mp hy (hxy ▸ hx)

include hq in
theorem dropped_bound [DecidableEq F] (h : IsForest G) :
    (dropped G q).card ≤ 2 * branching G + (univ.filter fun v => degree G v = 2).card := by
  let c (v) : ℕ := 2 * (degree G v - 2) + if degree G v = 2 then 1 else 0
  let A (K : Finset V) := edges G K ∩ dropped G q
  have bound (K) (hK : K ∈ parts G) : (A K).card ≤ ∑ v ∈ K, c v := by
    have hsub : A K ⊆ edges G K := inter_subset_left
    have he := h K hK
    by_cases h1 : K.card = 1
    · have := card_le_card hsub
      omega
    obtain ⟨a,ha,_,hs⟩ := hq.root K hK
    have hc : (A K).card < (edges G K).card := by
      apply card_lt_card
      refine ⟨hsub,fun hh => ?_⟩
      have hpos : 0 < (incidence G.free a).card := part_degree_pos hK h1 ha
      obtain ⟨f,hf⟩ := card_pos.mp hpos
      have hfa := (mem_incidence.mp hf).1
      have hdiag := mem_dropped.mp (mem_inter.mp (hh (edge_mem_of_incident hK ha hfa))).2
      obtain ⟨v,hv⟩ := Sym2.mem_iff_exists.mp hfa
      rw [hv,Sym2.map_mk,Sym2.mk_isDiag_iff] at hdiag
      have hv' := ((hs _ ha _ (part_closed hK ha hv)).mp hdiag).mp rfl
      exact G.free_loopless f (by rw [hv,hv',Sym2.mk_isDiag_iff])
    have hd : (∑ v ∈ K, degree G v) ≤ ∑ v ∈ K, (c v + 1) := by
      refine sum_le_sum fun v _ => ?_
      unfold c
      split <;> omega
    rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at hd
    have := h.degree_part hK
    omega
  have hsub : dropped G q ⊆ (parts G).biUnion A := by
    intro f hf
    obtain ⟨u,v,he⟩ : ∃ u v, G.free f = s(u,v) := by
      obtain ⟨u,v⟩ := G.free f
      exact ⟨u,v,rfl⟩
    obtain ⟨K,hK,hu⟩ := part_exists G u
    exact mem_biUnion.mpr ⟨K,hK,mem_inter.mpr
      ⟨edge_mem_of_incident hK hu (by rw [he]; exact Sym2.mem_mk_left ..),hf⟩⟩
  have hc := (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum bound))
  have hsum := sum_biUnion (parts_pairwise G) (f := c)
  simp only [id_eq,parts_cover] at hsum
  rw [← hsum] at hc
  simpa only [c,sum_add_distrib,← mul_sum,sum_boole,Nat.cast_id,branching] using hc

include hq in
theorem protected_lift [Fintype W] [Fintype E] [DecidableEq E]
    {P : Finset (Live G.paid q)} (hp : (G.contract q).Feasible P) :
    G.Protected (P.map (original G.paid q)) (dropped G q) := by
  intro S hs
  by_cases hok : ∀ f ∈ edgeCut G.free S, f ∉ dropped G q
  · left
    have he := hq.saturated S hok
    have hn : Cslib.WeightedCut.IsNonTrivialCut (S.image q) := by
      refine ⟨hs.1.image _,fun hu => hs.2 ?_⟩
      rw [← he,hu]
      exact eq_univ_of_forall (fun _ => (mem_lift q).mpr (mem_univ _))
    have hc := hp _ hn
    change 2 ≤ (edgeCut (project G.free q) (S.image q)).card +
      (edgeCut (project G.paid q) (S.image q) ∩ P).card at hc
    rwa [card_edgeCut,← card_map (original G.paid q),map_inter,map_edgeCut,he] at hc
  · push Not at hok
    obtain ⟨f,hf,hf'⟩ := hok
    exact .inr ⟨f,hf',hf⟩

end RootMap
end MAP.Forest
