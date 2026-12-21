/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Flexibility
public import CslibFrontier.Foundations.Combinatorics.Multigraph
public import CslibFrontier.Foundations.Combinatorics.WeightedCut
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Paying for one flexibility operation

Count original labels on the endpoint graph. The labels crossing any
confined component and those crossing W form disjoint subsets of the
labels crossing F. This avoids counting additional realizations of one
label. A label with coincident endpoints contributes to no cut.
-/

@[expose] public section
namespace MAP.Flexibility

open Finset MAP.Separator MAP.Matching
open Cslib.Combinatorics.HamiltonianAndGallai
open Cslib.Multigraph Cslib.WeightedCut

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    {J : SimpleGraph V} [DecidableRel J.Adj] {M : Finset (Sym2 V)}
    {r : V} {D : Finset (Finset V)} {F : Finset V}

namespace ChargeSet

/-- Each confined component is disjoint from F. -/
theorem disjoint_component (hc : ChargeSet J M r D F)
    {K : Finset V} (hK : K ∈ confined D (neighborhood J) F) : Disjoint K F :=
  hc.fresh.mono_left (mem_inducedCompFinsets_props J _ (hc.components (mem_filter.mp hK).1)).subset

/-- All component cuts used in the charge are nontrivial. -/
theorem component_shore (hc : ChargeSet J M r D F)
    {K : Finset V} (hK : K ∈ confined D (neighborhood J) F) : IsNonTrivialCut K := by
  have hK' := (mem_filter.mp hK).1
  exact ⟨(mem_inducedCompFinsets_props J _ (hc.components hK')).nonempty,
    fun h => hc.avoids K hK' (h.symm ▸ mem_univ _)⟩

/-- The root stays outside W because all of F is covered by the free matching. -/
theorem root_outside (hc : ChargeSet J M r D F) (hr : r ∉ matchedFinset M) :
    r ∉ F ∪ (confined D (neighborhood J) F).biUnion id := by
  intro h
  rcases mem_union.mp h with hf | hd
  · obtain ⟨f,hf'⟩ := hc.assignment
    obtain ⟨v,_,he⟩ := hf' ⟨r,hf⟩
    exact hr (mem_filter.mpr ⟨mem_univ _,_,he,Sym2.mem_mk_left ..⟩)
  · obtain ⟨K,hK,hrK⟩ := mem_biUnion.mp hd
    exact hc.avoids K (mem_filter.mp hK).1 hrK

theorem union_shore (hc : ChargeSet J M r D F) (hr : r ∉ matchedFinset M) :
    IsNonTrivialCut (F ∪ (confined D (neighborhood J) F).biUnion id) :=
  ⟨hc.minimal.nonempty.mono subset_union_left,fun h => hc.root_outside hr (h.symm ▸ mem_univ _)⟩

end ChargeSet

variable (ends : E → Sym2 V) (x : E → ℝ)

/-- The labels crossing a set are counted at least once by its
singleton cuts, also when the label map is not injective. -/
theorem cut_le_singletons (hx : ∀ e, 0 ≤ x e) (S : Finset V) :
    (∑ e ∈ edgeCut ends S, x e) ≤ ∑ v ∈ S, ∑ e ∈ edgeCut ends {v}, x e := by
  classical
  let t (v : V) := edgeCut ends {v}
  have hsub : edgeCut ends S ⊆ S.biUnion t := by
    intro e he
    obtain ⟨a,ha,b,hb,hab⟩ := mem_edgeCut.mp he
    refine mem_biUnion.mpr ⟨a,ha,mem_edgeCut.mpr ⟨a,mem_singleton_self _,b,?_,hab⟩⟩
    exact mem_compl.mpr (fun h => mem_compl.mp hb ((mem_singleton.mp h).symm ▸ ha))
  apply (sum_le_sum_of_subset_of_nonneg hsub (f := x) (fun e _ _ => hx e)).trans
  clear hsub
  change (∑ e ∈ S.biUnion t, x e) ≤ ∑ v ∈ S, ∑ e ∈ t v, x e
  induction S using Finset.induction_on with
  | empty => simp
  | @insert v S hv ih =>
    rw [biUnion_insert,sum_insert hv]
    have hn : 0 ≤ ∑ e ∈ t v ∩ S.biUnion t, x e := sum_nonneg fun e _ => hx e
    have hu := sum_union_inter (s₁ := t v) (s₂ := S.biUnion t) (f := x)
    linarith only [hn,hu,ih]

namespace ChargeSet

/-- Every label crossing a confined component has its opposite endpoint in F. -/
private theorem ends_in_F {K : Finset V} {e : E}
    (hgraph : toSimpleGraph ends ≤ J) (hK : K ∈ confined D (neighborhood J) F)
    (he : e ∈ edgeCut ends K) : ∃ v ∈ K, ∃ b ∈ F, ends e = s(v,b) := by
  obtain ⟨v,hv,b,hb,hvb⟩ := mem_edgeCut.mp he
  have hne : v ≠ b := fun h => mem_compl.mp hb (h ▸ hv)
  have hadj := hgraph (toSimpleGraph_adj.mpr ⟨hne,e,hvb⟩)
  exact ⟨v,hv,b,confined_exits K hK v hv b hadj (mem_compl.mp hb),hvb⟩

/-- Every label crossing W has its inner endpoint in F. -/
private theorem ends_from_F {e : E} (hgraph : toSimpleGraph ends ≤ J)
    (he : e ∈ edgeCut ends (F ∪ (confined D (neighborhood J) F).biUnion id)) :
    ∃ b ∈ F, ∃ v ∉ F ∪ (confined D (neighborhood J) F).biUnion id, ends e = s(b,v) := by
  obtain ⟨b,hb,v,hv,hbv⟩ := mem_edgeCut.mp he
  refine ⟨b,?_,v,mem_compl.mp hv,hbv⟩
  have hne : b ≠ v := fun h => mem_compl.mp hv (h ▸ hb)
  rcases mem_union.mp hb with hf | h
  · exact hf
  obtain ⟨K,hK,hbK⟩ := mem_biUnion.mp h
  have hadj := hgraph (toSimpleGraph_adj.mpr ⟨hne,e,hbv⟩)
  have hout : v ∉ K := fun h => mem_compl.mp hv (mem_union_right _ (mem_biUnion.mpr ⟨K,hK,h⟩))
  exact False.elim (mem_compl.mp hv (mem_union_left _ (confined_exits K hK b hbK v hadj hout)))

/-- Distinct confined components have disjoint boundary label sets. -/
theorem component_cuts_disjoint (hc : ChargeSet J M r D F)
    (hgraph : toSimpleGraph ends ≤ J) :
    (↑(confined D (neighborhood J) F) : Set (Finset V)).PairwiseDisjoint (edgeCut ends) := by
  intro K hK L hL hne
  apply disjoint_left.mpr
  intro e heK heL
  obtain ⟨v,hv,b,hb,hvb⟩ := ends_in_F ends hgraph hK heK
  obtain ⟨w,hw,c,_,hwc⟩ := ends_in_F ends hgraph hL heL
  have hd := MAP.Gallai.pairwise_components J (gallaiD J)
    (hc.components (mem_filter.mp hK).1) (hc.components (mem_filter.mp hL).1) hne
  rcases Sym2.eq_iff.mp (hvb.symm.trans hwc) with ⟨h,_⟩ | ⟨_,h⟩
  · exact disjoint_left.mp hd hv (h.symm ▸ hw)
  · exact disjoint_left.mp (hc.disjoint_component hL) hw (h ▸ hb)

variable [DecidableEq E]

/-- Every label leaving a confined component lies entirely in W. -/
theorem union_cut_disjoint (hgraph : toSimpleGraph ends ≤ J) :
    Disjoint ((confined D (neighborhood J) F).biUnion (edgeCut ends))
      (edgeCut ends (F ∪ (confined D (neighborhood J) F).biUnion id)) := by
  apply disjoint_left.mpr
  intro e hinside houtside
  obtain ⟨L,hL,he⟩ := mem_biUnion.mp hinside
  obtain ⟨v,hv,b,hb,hvb⟩ := ends_in_F ends hgraph hL he
  obtain ⟨c,_,w,hw,hcw⟩ := ends_from_F ends hgraph houtside
  rcases Sym2.eq_iff.mp (hvb.symm.trans hcw) with ⟨_,h⟩ | ⟨h,_⟩
  · exact hw (mem_union_left _ (h ▸ hb))
  · exact hw (mem_union_right _ (mem_biUnion.mpr ⟨L,hL,h ▸ hv⟩))

/-- The extra cut of W and the component cuts all draw on the cut of F. -/
theorem cuts_subset (hc : ChargeSet J M r D F) (hgraph : toSimpleGraph ends ≤ J) :
    (confined D (neighborhood J) F).biUnion (edgeCut ends) ∪
      edgeCut ends (F ∪ (confined D (neighborhood J) F).biUnion id) ⊆ edgeCut ends F := by
  intro e he
  rcases mem_union.mp he with hi | ho
  · obtain ⟨L,hL,heL⟩ := mem_biUnion.mp hi
    obtain ⟨v,hv,b,hb,hvb⟩ := ends_in_F ends hgraph hL heL
    exact mem_edgeCut.mpr ⟨b,hb,v,mem_compl.mpr (disjoint_left.mp (hc.disjoint_component hL) hv),
      hvb.trans Sym2.eq_swap⟩
  · obtain ⟨b,hb,v,hv,hbv⟩ := ends_from_F ends hgraph ho
    exact mem_edgeCut.mpr ⟨b,hb,v,mem_compl.mpr (fun h => hv (mem_union_left _ h)),hbv⟩

omit [DecidableEq E] in
/-- The sum of the component cuts and the union cut is bounded by the
cut of F, separately for any nonnegative weighting of any label set. -/
theorem sum_cuts (hc : ChargeSet J M r D F) (hgraph : toSimpleGraph ends ≤ J)
    (hx : ∀ e, 0 ≤ x e) :
    (∑ K ∈ confined D (neighborhood J) F, ∑ e ∈ edgeCut ends K, x e) +
      (∑ e ∈ edgeCut ends (F ∪ (confined D (neighborhood J) F).biUnion id), x e) ≤
      ∑ e ∈ edgeCut ends F, x e := by
  classical
  rw [← sum_biUnion (hc.component_cuts_disjoint ends hgraph),
    ← sum_union (union_cut_disjoint ends hgraph)]
  exact sum_le_sum_of_subset_of_nonneg (hc.cuts_subset ends hgraph) (fun e _ _ => hx e)

omit [DecidableEq E] in
/-- Each cut carries two units of mass. There is one extra cut beyond
the number of separator vertices. -/
theorem cut_lower (hc : ChargeSet J M r D F) (hgraph : toSimpleGraph ends ≤ J)
    (hx : ∀ e, 0 ≤ x e)
    (hcomp : ∀ L ∈ confined D (neighborhood J) F, 2 ≤ ∑ e ∈ edgeCut ends L, x e)
    (hunion : 2 ≤ ∑ e ∈ edgeCut ends (F ∪ (confined D (neighborhood J) F).biUnion id), x e) :
    2 * (F.card : ℝ) + 2 ≤ ∑ e ∈ edgeCut ends F, x e := by
  have hsum : (∑ _K ∈ confined D (neighborhood J) F, (2 : ℝ)) ≤
      ∑ K ∈ confined D (neighborhood J) F, ∑ e ∈ edgeCut ends K, x e :=
    sum_le_sum hcomp
  rw [sum_const,nsmul_eq_mul,hc.tight,mul_comm] at hsum
  exact (add_le_add hsum hunion).trans (hc.sum_cuts ends x hgraph hx)

omit [DecidableEq E] in
/-- The local charge hypothesis of the flexibility theorem. The edge
map need not be injective or loopless. Only the original projected
labels carry weight, even if J contains additional adjacencies. -/
theorem charge (hc : ChargeSet J M r D F) (hgraph : toSimpleGraph ends ≤ J)
    (hx : ∀ e, 0 ≤ x e)
    (hcomp : ∀ L ∈ confined D (neighborhood J) F, 2 ≤ ∑ e ∈ edgeCut ends L, x e)
    (hunion : 2 ≤ ∑ e ∈ edgeCut ends (F ∪ (confined D (neighborhood J) F).biUnion id), x e)
    (w : V → ℝ) (hdeg : ∀ v ∈ F, (∑ e ∈ edgeCut ends {v}, x e) ≤ 2 + w v) :
    2 ≤ ∑ v ∈ F, w v := by
  have h := (hc.cut_lower ends x hgraph hx hcomp hunion).trans (cut_le_singletons ends x hx F)
  have he := h.trans (sum_le_sum hdeg)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at he
  linarith only [he]

omit [DecidableEq E] in
/-- The same charge bound with separate free and paid label types,
as in the original network. The projected labels may have become loops. -/
theorem charge_free_paid {B : Type*} [Fintype B] (free : B → Sym2 V)
    (hc : ChargeSet J M r D F) (hfree : toSimpleGraph free ≤ J)
    (hpaid : toSimpleGraph ends ≤ J) (hx : ∀ e, 0 ≤ x e)
    (hcomp : ∀ L ∈ confined D (neighborhood J) F,
      2 ≤ ((edgeCut free L).card : ℝ) + ∑ e ∈ edgeCut ends L, x e)
    (hunion : let W := F ∪ (confined D (neighborhood J) F).biUnion id
      2 ≤ ((edgeCut free W).card : ℝ) + ∑ e ∈ edgeCut ends W, x e)
    (w : V → ℝ)
    (hdeg : ∀ v ∈ F, ((edgeCut free {v}).card : ℝ) +
      (∑ e ∈ edgeCut ends {v}, x e) ≤ 2 + w v) :
    2 ≤ ∑ v ∈ F, w v := by
  have h1 : ∀ _ : B, (0 : ℝ) ≤ 1 := fun _ => zero_le_one
  have hf := (hc.sum_cuts free (fun _ => 1) hfree h1).trans
    (cut_le_singletons free (fun _ => 1) h1 F)
  simp only [sum_const,nsmul_eq_mul,mul_one] at hf
  have hp := (hc.sum_cuts ends x hpaid hx).trans (cut_le_singletons ends x hx F)
  have hlo : (∑ _K ∈ confined D (neighborhood J) F, (2 : ℝ)) ≤
      ∑ K ∈ confined D (neighborhood J) F,
        (((edgeCut free K).card : ℝ) + ∑ e ∈ edgeCut ends K, x e) := sum_le_sum hcomp
  rw [sum_const,nsmul_eq_mul,hc.tight,sum_add_distrib] at hlo
  have hhi := sum_le_sum hdeg
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul] at hhi
  dsimp only at hunion
  linarith only [hf,hp,hlo,hhi,hunion]

end ChargeSet
end MAP.Flexibility
