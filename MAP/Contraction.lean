/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Spec
public import MAP.Blocks
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Labelled contractions and cuts

Contracting along a vertex map deletes exactly the labels whose endpoints
have the same image. Surviving labels keep their identities even when
several of them acquire the same unordered pair of endpoints.
-/

@[expose] public section

namespace MAP.Contraction
open Finset Cslib.Multigraph Cslib.WeightedCut

variable {V W I : Type} (ends : I → Sym2 V) (q : V → W)

/-- The labels retained after loops are dropped. -/
abbrev Live := {i : I // ¬ ((ends i).map q).IsDiag}

/-- The new unordered endpoints of a surviving label. -/
def project (i : Live ends q) : Sym2 W := (ends i.val).map q

/-- Inclusion of the surviving labels into the original label set. -/
def original : Live ends q ↪ I := ⟨Subtype.val, Subtype.val_injective⟩

@[simp] theorem original_apply (i : Live ends q) : original ends q i = i.val := rfl

variable [Fintype V] [Fintype W] [DecidableEq W]

/-- Pull a shore back to the original vertices. -/
def lift (S : Finset W) : Finset V := univ.filter (fun v => q v ∈ S)

omit [Fintype W] in
@[simp] theorem mem_lift {S : Finset W} {v : V} : v ∈ lift q S ↔ q v ∈ S := by
  simp [lift]

theorem nontrivial_lift (hq : Function.Surjective q) {S : Finset W}
    (hS : IsNonTrivialCut S) : IsNonTrivialCut (lift q S) := by
  obtain ⟨w, hw⟩ := hS.1
  obtain ⟨v, rfl⟩ := hq w
  refine ⟨⟨v, (mem_lift q).mpr hw⟩, fun h => hS.2 (eq_univ_of_forall ?_)⟩
  intro b
  obtain ⟨a, rfl⟩ := hq b
  exact (mem_lift q).mp (h.symm ▸ mem_univ a)

variable [Fintype I] [DecidableEq V]

/-- The crossing condition is unchanged when we project endpoints
and pull back the shore, even for labels that become loops. -/
theorem mem_cut_lift (S : Finset W) {i : I} :
    i ∈ edgeCut ends (lift q S) ↔ i ∈ edgeCut (Sym2.map q ∘ ends) S := by
  simp only [mem_edgeCut, mem_compl, mem_lift, Function.comp_apply]
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    exact ⟨q a, ha, q b, hb, by rw [hab, Sym2.map_mk]⟩
  · rintro ⟨u, hu, v, hv, huv⟩
    obtain ⟨a, b, hab⟩ : ∃ a b, ends i = s(a,b) := by
      obtain ⟨a,b⟩ := ends i
      exact ⟨a,b,rfl⟩
    rw [hab, Sym2.map_mk, Sym2.eq_iff] at huv
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨a,hu,b,hv,hab⟩
    · exact ⟨b,hu,a,hv,hab.trans Sym2.eq_swap⟩

theorem live_of_crossing {S : Finset W} {i : I}
    (hi : i ∈ edgeCut ends (lift q S)) : ¬ ((ends i).map q).IsDiag := by
  obtain ⟨a, ha, b, hb, hab⟩ := mem_edgeCut.mp ((mem_cut_lift ends q S).mp hi)
  change (ends i).map q = s(a,b) at hab
  rw [hab, Sym2.mk_isDiag_iff]
  rintro rfl
  exact (mem_compl.mp hb) ha

/-- The two cuts contain exactly the same original labels. -/
theorem map_edgeCut (S : Finset W) :
    (edgeCut (project ends q) S).map (original ends q) = edgeCut ends (lift q S) := by
  ext i
  rw [mem_map]
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact (mem_cut_lift ends q S).mpr (by simpa only [mem_edgeCut, original_apply,
      project, Function.comp_apply] using hj)
  · intro hi
    refine ⟨⟨i,live_of_crossing ends q hi⟩,?_,rfl⟩
    simpa only [mem_edgeCut, project, Function.comp_apply] using (mem_cut_lift ends q S).mp hi

theorem card_edgeCut (S : Finset W) :
    (edgeCut (project ends q) S).card = (edgeCut ends (lift q S)).card := by
  rw [← map_edgeCut ends q S, card_map]

theorem sum_edgeCut {R : Type*} [AddCommMonoid R] (x : I → R) (S : Finset W) :
    (∑ i ∈ edgeCut (project ends q) S, x i.val) = ∑ i ∈ edgeCut ends (lift q S), x i := by
  rw [← map_edgeCut ends q S, sum_map]
  rfl

omit [Fintype W] [Fintype V] [DecidableEq V] in
/-- The lost mass is exactly that of labels internal to a fibre. -/
theorem sum_project_add_internal {R : Type*} [AddCommMonoid R] (x : I → R) :
    (∑ i : Live ends q, x i.val) +
        (∑ i : {i // ((ends i).map q).IsDiag}, x i.val) = ∑ i, x i := by
  rw [add_comm]
  exact Fintype.sum_subtype_add_sum_subtype (fun i => ((ends i).map q).IsDiag) x

omit [Fintype W] [Fintype V] [DecidableEq V] in
theorem sum_project_le {x : I → ℝ} (hx : ∀ i, 0 ≤ x i) :
    (∑ i : Live ends q, x i.val) ≤ ∑ i, x i := by
  rw [← sum_project_add_internal ends q x]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ => hx i.val)

/-- The labels of a chosen set that remain available after contraction. -/
def retain [DecidableEq I] (P : Finset I) : Finset (Live ends q) :=
  univ.filter (fun i => i.val ∈ P)

theorem card_edgeCut_retain [DecidableEq I] (P : Finset I) (S : Finset W) :
    (edgeCut (project ends q) S ∩ retain ends q P).card =
      (edgeCut ends (lift q S) ∩ P).card := by
  rw [← map_edgeCut ends q S, ← card_map (original ends q)]
  congr 1
  ext i
  simp only [mem_map, mem_inter, retain, mem_filter, mem_univ, true_and, original_apply]
  constructor
  · rintro ⟨j,⟨hj,hp⟩,rfl⟩
    exact ⟨⟨j,hj,rfl⟩,hp⟩
  · rintro ⟨⟨j,hj,rfl⟩,hp⟩
    exact ⟨j,⟨hj,hp⟩,rfl⟩

end MAP.Contraction

namespace MAP.Network

open Finset Cslib.Multigraph Cslib.WeightedCut MAP.Contraction
variable {V W F E : Type} (G : Network V F E) (q : V → W)

/-- Preserve each type of label separately and discard loops. -/
def contract : Network W (Live G.free q) (Live G.paid q) where
  free := project G.free q
  paid := project G.paid q
  free_loopless f := f.property
  paid_loopless e := e.property

variable [Fintype V] [Fintype W] [Fintype F] [Fintype E] [DecidableEq V] [DecidableEq W]

theorem cutBounds_contract (hq : Function.Surjective q)
    {x : E → ℝ} (hx : G.CutBounds x) :
    (G.contract q).CutBounds (fun e => x e.val) := by
  intro S hS
  simp only [contract, card_edgeCut, sum_edgeCut]
  exact hx _ (nontrivial_lift q hq hS)

theorem lpFeasible_contract (hq : Function.Surjective q)
    {x : E → ℝ} (hx : G.LPFeasible x) :
    (G.contract q).LPFeasible (fun e => x e.val) :=
  ⟨fun i => hx.1 i.val, G.cutBounds_contract q hq hx.2⟩

theorem feasible_contract [DecidableEq E] (hq : Function.Surjective q)
    {P : Finset E} (hP : G.Feasible P) :
    (G.contract q).Feasible (retain G.paid q P) := by
  intro S hS
  simp only [contract, card_edgeCut, card_edgeCut_retain]
  exact hP _ (nontrivial_lift q hq hS)

theorem project_cut_bound (hq : Function.Surjective q)
    (hf : ∀ f, ((G.free f).map q).IsDiag) {x : E → ℝ} (hx : G.CutBounds x)
    {S : Finset W} (hS : IsNonTrivialCut S) :
    2 ≤ ∑ e ∈ edgeCut (project G.paid q) S, x e.val := by
  have he : edgeCut G.free (lift q S) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun f h => live_of_crossing G.free q h (hf f)
  have hc := hx _ (nontrivial_lift q hq hS)
  rw [sum_edgeCut]
  simpa only [he, card_empty, Nat.cast_zero, zero_add] using hc

variable [DecidableEq F] (hm : G.FreeMatching)

/-- All cuts of the block graph have paid weight at least two. -/
theorem block_cut_bound {x : E → ℝ} (hx : G.CutBounds x)
    {S : Finset G.Block} (hS : IsNonTrivialCut S) :
    2 ≤ ∑ e ∈ edgeCut (project G.paid (G.blockOf hm)) S, x e.val :=
  G.project_cut_bound _ (G.blockOf_surjective hm) (G.blockOf_free hm) hx hS

/-- Full feasibility supplies at least two distinct paid labels on each block cut. -/
theorem block_cut_card [DecidableEq E] (hG : G.Feasible univ)
    {S : Finset G.Block} (hS : IsNonTrivialCut S) :
    2 ≤ (edgeCut (project G.paid (G.blockOf hm)) S).card := by
  have he : edgeCut G.free (lift (G.blockOf hm) S) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun f h =>
      live_of_crossing G.free (G.blockOf hm) h (G.blockOf_free hm f)
  have hc := hG _ (nontrivial_lift _ (G.blockOf_surjective hm) hS)
  rw [card_edgeCut]
  simpa only [he, card_empty, inter_univ, zero_add] using hc

omit [Fintype V] in
theorem block_mass_le {x : E → ℝ} (hx : ∀ i, 0 ≤ x i) :
    (∑ e : Live G.paid (G.blockOf hm), x e.val) ≤ ∑ e, x e :=
  sum_project_le _ _ hx

end MAP.Network

namespace MAP.Contraction

open Finset Cslib.Multigraph Cslib.WeightedCut

variable {V I J : Type} [Fintype I] [Fintype J] [DecidableEq J] (π : I → J)

/-- When distinct labels give the same adjacency, sum their weights. -/
def aggregate (x : I → ℝ) (j : J) : ℝ := ∑ i with π i = j, x i

omit [Fintype J] in
theorem aggregate_nonneg {x : I → ℝ} (hx : ∀ i, 0 ≤ x i) (j : J) :
    0 ≤ aggregate π x j := sum_nonneg fun i _ => hx i

theorem sum_aggregate (x : I → ℝ) : ∑ j, aggregate π x j = ∑ i, x i :=
  sum_fiberwise_of_maps_to (fun i _ => mem_univ (π i)) x

/-- Aggregating parallel labels preserves the weight of each cut. -/
theorem sum_edgeCut_aggregate [Fintype V] [DecidableEq V]
    (ends : J → Sym2 V) (x : I → ℝ) (S : Finset V) :
    (∑ j ∈ edgeCut ends S, aggregate π x j) = ∑ i ∈ edgeCut (ends ∘ π) S, x i := by
  have he (i : I) : i ∈ edgeCut (ends ∘ π) S ↔ π i ∈ edgeCut ends S := by
    simp only [mem_edgeCut, Function.comp_apply]
  have hm : ∀ i ∈ edgeCut (ends ∘ π) S, π i ∈ edgeCut ends S := fun _ hi => (he _).mp hi
  rw [← sum_fiberwise_of_maps_to hm x]
  refine sum_congr rfl fun j hj => ?_
  unfold aggregate
  refine sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [mem_filter, mem_univ, true_and, he]
  exact ⟨fun h => ⟨h.symm ▸ hj,h⟩, And.right⟩

end MAP.Contraction

namespace MAP.Network

open Finset Cslib.Multigraph Cslib.WeightedCut MAP.Contraction

variable {V F E : Type} (G : Network V F E) [Fintype F] [DecidableEq V]
    (hm : G.FreeMatching)

/-- Simple graph used for the matching computations on blocks. -/
def blockGraph : SimpleGraph G.Block :=
  toSimpleGraph (project G.paid (G.blockOf hm))

/-- Every surviving paid label determines an edge of the simple block graph. -/
def blockEdge (e : Live G.paid (G.blockOf hm)) : (G.blockGraph hm).edgeSet :=
  ⟨project G.paid (G.blockOf hm) e, by
    rw [blockGraph, edgeSet_toSimpleGraph]
    exact ⟨⟨e, rfl⟩, e.property⟩⟩

variable [Fintype E] [DecidableEq F]

instance blockGraphDecidable : DecidableRel (G.blockGraph hm).Adj :=
  fun _ _ => decidable_of_iff _ (toSimpleGraph_adj.symm)

variable [Fintype V]

theorem blockGraph_connected [DecidableEq E] (hG : G.IsInstance) :
    (G.blockGraph hm).Connected := by
  refine (connected_toSimpleGraph_iff _).mpr ⟨?_, fun S hS hn => ?_⟩
  · have hV := hG.1
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
    exact ⟨G.blockOf hm v⟩
  · exact card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2)
      (G.block_cut_card hm hG.2.2 (S := S) ⟨hS, hn⟩))

/-- Cut bound and total mass for the simple weighted graph in Theorem 4.1.
Only its adjacency is used by the algorithm. -/
theorem blockGraph_weights {x : E → ℝ} (h0 : ∀ i, 0 ≤ x i) (hx : G.CutBounds x) :
    ∃ w : (G.blockGraph hm).edgeSet → ℝ, (∀ a, 0 ≤ w a) ∧ (∑ a, w a) ≤ ∑ e, x e ∧
      ∀ S : Finset G.Block, IsNonTrivialCut S →
        2 ≤ ∑ a ∈ edgeCut (fun a : (G.blockGraph hm).edgeSet => a.val) S, w a := by
  let y : Live G.paid (G.blockOf hm) → ℝ := fun e => x e.val
  refine ⟨aggregate (G.blockEdge hm) y, aggregate_nonneg _ (fun i => h0 i.val), ?_, ?_⟩
  · rw [sum_aggregate]
    exact G.block_mass_le hm h0
  · intro S hS
    rw [sum_edgeCut_aggregate]
    exact G.block_cut_bound hm hx hS

end MAP.Network
