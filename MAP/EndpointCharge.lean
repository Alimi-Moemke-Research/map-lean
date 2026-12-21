/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Endpoint
public import MAP.Charge
public import MAP.Contraction
public import MAP.Induced
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Charging endpoint flexibility to the original network

Flexible pairs are interchangeable, so a charged vertex and its
exposable mate belong to a genuine, unflagged pair. Their singleton
fibres give nonempty original shores for every component cut and
for the union cut. The active blocks give a vertex outside each shore.
We count the original free and paid labels, including any labels
parallel to a free edge, always using their original attachments.
-/

@[expose] public section
namespace MAP.Endpoint

open Finset MAP.Separator MAP.Matching MAP.Flexibility
open Cslib.Combinatorics.HamiltonianAndGallai
open Cslib.Multigraph Cslib.WeightedCut

/-- Interchanging twins carries a maximum matching missing one to
a maximum matching missing the other. -/
theorem twin_exposure {W : Type*} [Fintype W] [DecidableEq W]
    {J : SimpleGraph W} [DecidableRel J.Adj] {p q : W}
    (hpq : ∀ z, J.Adj p z → q ≠ z → J.Adj q z)
    (hqp : ∀ z, J.Adj q z → p ≠ z → J.Adj p z)
    (hq : q ∈ gallaiD J) : p ∈ gallaiD J := by
  let τ := Equiv.swap p q
  have move (a b : W) (h : J.Adj a b) (hne : τ a ≠ b) : J.Adj (τ a) b := by
    by_cases ha : a = p
    · subst a
      rw [show τ p = q from Equiv.swap_apply_left ..] at hne ⊢
      exact hpq _ h hne
    by_cases ha' : a = q
    · subst a
      rw [show τ q = p from Equiv.swap_apply_right ..] at hne ⊢
      exact hqp _ h hne
    rwa [show τ a = a from Equiv.swap_apply_of_ne_of_ne ha ha']
  have swap (a b : W) (h : J.Adj a b) : J.Adj (τ a) (τ b) := by
    by_cases he : τ a = b
    · subst b
      rw [show τ (τ a) = a from Equiv.swap_apply_self ..]
      exact h.symm
    exact (move b _ (move _ _ h he).symm (τ.injective.ne h.ne')).symm
  have adj (a b : W) : J.Adj a b ↔ J.Adj (τ a) (τ b) :=
    ⟨swap a b,fun h => by simpa only [τ,Equiv.swap_apply_self] using swap _ _ h⟩
  obtain ⟨M,hM,hu⟩ := (mem_gallaiD_iff J q).mp hq
  refine (mem_gallaiD_iff J p).mpr ⟨M.map τ.toEmbedding.sym2Map,
    ⟨(matching_map_iff τ.toEmbedding adj).mpr hM.1,(card_map _).trans hM.2⟩,?_⟩
  rw [matched_map]
  intro hv
  obtain ⟨a,ha,he⟩ := mem_map.mp hv
  have h : a = q := τ.injective (he.trans (Equiv.swap_apply_right p q).symm)
  exact hu (h ▸ ha)

variable {V F E : Type} (G : Network V F E) (A : Finset G.Block)
    [DecidableEq V] [DecidableEq F] [Fintype F] (hm : G.FreeMatching)
    (o : Orientation G) [Fintype V] [Fintype E]
    {S : Finset F} {D : Finset (Finset (Point G A))} {B : Finset (Point G A)}

/-- Both endpoints of a flexible pair have the same exposure status. -/
theorem flexible_exposure {p q : Point G A} (ht : tag G A p = tag G A q)
    (hf : flexible G S (tag G A p)) (hq : q ∈ gallaiD (graph G A hm o S)) :
    p ∈ gallaiD (graph G A hm o S) :=
  twin_exposure (fun _ => shift G A hm o S ht hf)
    (fun _ => shift G A hm o S ht.symm (ht ▸ hf)) hq

/-- No flexible pair meets the Gallai–Edmonds separator. The mate
of a separator vertex belongs to a component of exposable vertices. -/
theorem separator_inflexible {p : Point G A} (hp : p ∈ gallaiA (graph G A hm o S)) :
    ¬ flexible G S (tag G A p) := by
  let J := graph G A hm o S
  have hM := matching_ok G A hm o S
  have hone := matching_card G A
  have hr := matching_misses_root G A
  have hD : none ∈ gallaiD J :=
    (mem_gallaiD_iff J none).mpr ⟨_,near_perfect_edge_max hM hone,hr⟩
  let R := iterInducedNbh J (gallaiD J) (gallaiD J).card {none}
  have hR : R ∈ inducedCompFinsets J (gallaiD J) := mem_image.mpr ⟨none,hD,rfl⟩
  have hrR : none ∈ R := subset_iterInducedNbh J _ _ _ (mem_singleton_self _)
  obtain ⟨f,hf⟩ := gallai_root_assignment hM hone hR hrR hr
  obtain ⟨q,hq,he⟩ := hf ⟨p,hp⟩
  have hqD := (mem_inducedCompFinsets_props J _ (mem_erase.mp (f ⟨p,hp⟩).property).2).subset hq
  intro h
  exact disjoint_left.mp (gallai_partition_props J).disjoint_DA
    (flexible_exposure G A hm o (matching_tag G A he) h hqD) hp

omit [Fintype V] [Fintype E] in
/-- Each endpoint of a genuine inactive pair represents exactly one
original vertex. No such claim is needed for artificial endpoints. -/
theorem project_unique {p : Point G A} (hp : ¬ flexible G ∅ (tag G A p)) :
    ∃! v, project G A hm o v = p := by
  rcases p with _ | ⟨⟨f | u,hb⟩,t⟩
  · exact False.elim (hp trivial)
  · obtain ⟨x,y,hxy⟩ : ∃ x y, G.free f = s(x,y) := by
      obtain ⟨x,y⟩ := G.free f
      exact ⟨x,y,rfl⟩
    have hex : ∃ v, v ∈ G.free f ∧ o.side v = t := by
      rw [hxy]
      by_cases hx : o.side x = t
      · exact ⟨x,Sym2.mem_mk_left ..,hx⟩
      have hne := o.separates f x y hxy
      refine ⟨y,Sym2.mem_mk_right ..,?_⟩
      exact (Bool.eq_not_of_ne hne.symm).trans (Bool.eq_not_of_ne (Ne.symm hx)).symm
    obtain ⟨v,hv,ht⟩ := hex
    refine ⟨v,(project_some G A hm o).mpr ⟨(G.blockOf_eq_pair hm).mpr hv,ht⟩,?_⟩
    intro w hw
    obtain ⟨hwf,hwt⟩ := (project_some G A hm o).mp hw
    by_contra hne
    obtain ⟨i,hi⟩ := (G.same_block_iff hm hne).mp
      (hwf.trans ((G.blockOf_eq_pair hm).mpr hv).symm)
    exact o.separates i w v hi (hwt.trans ht.symm)
  · exact False.elim (hp trivial)

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq F] [Fintype F] in
theorem genuine_of_inflexible {p : Point G A} (hp : ¬ flexible G S (tag G A p)) :
    ¬ flexible G ∅ (tag G A p) := by
  rcases he : tag G A p with _ | (f|v) <;> rw [he] at hp <;> simp_all [flexible]

/-- The weight of an endpoint is the slack of its original vertex.
The root and the artificial pairs receive zero weight. The definition
is independent of the current flexibility flags. -/
noncomputable def weight (x : E → ℝ) (p : Point G A) : ℝ :=
  if flexible G ∅ (tag G A p) then 0
  else Contraction.aggregate (project G A hm o) (G.excess x) p

variable {x : E → ℝ}

theorem weight_nonneg (hV : 2 ≤ Fintype.card V) (hx : G.CutBounds x) (p : Point G A) :
    0 ≤ weight G A hm o x p := by
  unfold weight
  split
  · exact le_rfl
  · exact Contraction.aggregate_nonneg _ (G.excess_nonneg hV hx) p

/-- The total weight available for flexibility is at most twice ξ. -/
theorem sum_weight_le (hV : 2 ≤ Fintype.card V) (hx : G.CutBounds x) :
    (∑ p, weight G A hm o x p) ≤
      2 * ((∑ e, x e) - ((Fintype.card V : ℝ) - (Fintype.card F : ℝ))) := by
  rw [mul_sub,← G.sum_excess,← Contraction.sum_aggregate (project G A hm o)]
  refine sum_le_sum fun p _ => ?_
  unfold weight
  split
  · exact Contraction.aggregate_nonneg _ (G.excess_nonneg hV hx) p
  · exact le_rfl

omit [Fintype E] in
private theorem projected_cut {I : Type} [Fintype I] (ends : I → Sym2 V)
    (L : Finset (Point G A)) :
    edgeCut (Sym2.map (project G A hm o) ∘ ends) L =
      edgeCut ends (Contraction.lift (project G A hm o) L) := by
  ext i
  exact (Contraction.mem_cut_lift _ _ L).symm

/-- The projected degree of a genuine endpoint counts precisely
the original incidences, regardless of parallel links. -/
theorem degree_eq (x : E → ℝ) {p : Point G A} (hp : ¬ flexible G ∅ (tag G A p)) :
    ((edgeCut (Sym2.map (project G A hm o) ∘ G.free) {p}).card : ℝ) +
      (∑ e ∈ edgeCut (Sym2.map (project G A hm o) ∘ G.paid) {p}, x e) =
      2 + weight G A hm o x p := by
  obtain ⟨v,hv,huniq⟩ := project_unique G A hm o hp
  have he : Contraction.lift (project G A hm o) {p} = {v} := by
    ext w
    rw [Contraction.mem_lift,mem_singleton,mem_singleton]
    exact ⟨huniq _,fun h => h.symm ▸ hv⟩
  have hg : univ.filter (fun w => project G A hm o w = p) = ({v} : Finset V) := by
    simpa only [Contraction.lift,mem_singleton] using he
  rw [projected_cut,projected_cut,he,weight,ite_eq_right hp,Contraction.aggregate,hg,
    sum_singleton,Network.excess,add_sub_cancel]

/-- For the cuts used in the charge, an unflagged endpoint on the
chosen shore and the root on the other side witness nontriviality. -/
theorem projected_bound (ha : A.Nonempty) (hx : G.CutBounds x) {L : Finset (Point G A)}
    (hr : none ∉ L) {p : Point G A} (hp : p ∈ L) (hg : ¬ flexible G ∅ (tag G A p)) :
    2 ≤ ((edgeCut (Sym2.map (project G A hm o) ∘ G.free) L).card : ℝ) +
      ∑ e ∈ edgeCut (Sym2.map (project G A hm o) ∘ G.paid) L, x e := by
  rw [projected_cut,projected_cut]
  obtain ⟨v,hv,_⟩ := project_unique G A hm o hg
  obtain ⟨b,hb⟩ := ha
  obtain ⟨r,hrb⟩ := G.blockOf_surjective hm b
  have hr' := (project_none G A hm o (v := r)).mpr (hrb.symm ▸ hb)
  refine hx _ ⟨⟨v,(Contraction.mem_lift _).mpr (hv.symm ▸ hp)⟩,fun h => hr ?_⟩
  exact hr' ▸ (Contraction.mem_lift _).mp (h.symm ▸ mem_univ r)

/-- The selected separator pays for one new flexibility flag. Every
confined component contains the mate of one charged vertex, so its
cut lifts even though the projection can miss artificial endpoints. -/
theorem charge (ha : A.Nonempty) (hx : G.LPFeasible x)
    (hc : ChargeSet (graph G A hm o S) (matching G A) none D B) :
    2 ≤ ∑ p ∈ B, weight G A hm o x p := by
  have hg (p : Point G A) (hp : p ∈ B) : ¬ flexible G ∅ (tag G A p) :=
    genuine_of_inflexible G A (separator_inflexible G A hm o (hc.separator hp))
  refine hc.charge_free_paid _ x _ (project_free G A hm o S) (project_paid G A hm o S)
    (fun e => (hx.1 e).1) ?_ ?_ _ (fun p hp => (degree_eq G A hm o x (hg p hp)).le)
  · intro K hK
    obtain ⟨f,hf⟩ := hc.assignment
    obtain ⟨p,hp⟩ := f.surjective ⟨K,hK⟩
    obtain ⟨q,hq,he⟩ := hf p
    rw [hp] at hq
    refine projected_bound G A hm o ha hx.2 (hc.avoids K (mem_filter.mp hK).1) hq ?_
    rw [← matching_tag G A he]
    exact hg _ p.property
  · obtain ⟨p,hp⟩ := hc.minimal.nonempty
    exact projected_bound G A hm o ha hx.2 (hc.root_outside (matching_misses_root G A))
      (mem_union_left _ hp) (hg _ hp)

/-- Every completed flexibility run starting with no flags uses
at most ξ flags, simultaneously for all feasible LP vectors. -/
theorem run_bound (ha : A.Nonempty)
    (run : Run (graph G A hm o) (matching G A) none ∅ S)
    (hV : 2 ≤ Fintype.card V) (hx : G.LPFeasible x) :
    (S.card : ℝ) ≤ (∑ e, x e) - ((Fintype.card V : ℝ) - (Fintype.card F : ℝ)) := by
  have h := run.total_charge (weight G A hm o x) (weight_nonneg G A hm o hV hx.2)
    (fun _ _ _ => charge G A hm o ha hx)
  linarith only [h,sum_weight_le G A hm o hV hx.2]

/-- The same budget in terms of the number of blocks. -/
theorem run_bound_blocks (ha : A.Nonempty)
    (run : Run (graph G A hm o) (matching G A) none ∅ S)
    (hV : 2 ≤ Fintype.card V) (hx : G.LPFeasible x) :
    (S.card : ℝ) ≤ (∑ e, x e) - (Fintype.card G.Block : ℝ) := by
  have he : (Fintype.card V : ℝ) - (Fintype.card F : ℝ) = Fintype.card G.Block := by
    apply sub_eq_iff_eq_add.mpr
    rw [← Nat.cast_add,G.card_block_add_free hm]
  rw [← he]
  exact run_bound G A hm o ha run hV hx

/-- The structural and accounting assertions of the flexibility lemma
hold for every nonempty active set, in particular a single initial
root block. The flags are chosen before the LP vector. -/
theorem prepare_bound [DecidableEq E] (ha : A.Nonempty) (hG : G.IsInstance) :
    ∃ T, Run (graph G A hG.2.1 o) (matching G A) none ∅ T ∧
      IsFactorCritical (graph G A hG.2.1 o T) ∧ T.card + 1 ≤ Fintype.card (Point G A) ∧
      ∀ x : E → ℝ, G.LPFeasible x →
        (T.card : ℝ) ≤ (∑ e, x e) - (Fintype.card G.Block : ℝ) := by
  obtain ⟨T,run,hcrit,hsize,_⟩ := prepare G A hG.2.1 o ha hG.2.2
  exact ⟨T,run,hcrit,hsize,fun _ => run_bound_blocks G A hG.2.1 o ha run hG.1⟩

end MAP.Endpoint
