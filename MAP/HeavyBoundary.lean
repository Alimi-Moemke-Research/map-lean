/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Unused
public import MAP.ConfinedCut
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# The heaviest paid link crossing a confined component

All positive links on the boundary leave the candidate set in this step.
Their number controls how much mass is removed by buying a single cycle.
-/

@[expose] public section
noncomputable section
namespace MAP.Endpoint

open Finset MAP.Separator MAP.Matching MAP.Flexibility
open Cslib.Combinatorics.HamiltonianAndGallai
open Cslib.Multigraph Cslib.WeightedCut

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq F] [DecidableEq E]
    (G : Network V F E) (A : Finset G.Block) (hm : G.FreeMatching)
    (o : Orientation G) (x : E → ℝ)

variable {x} {S : Finset F} {D : Finset (Finset (Point G A))} {B K : Finset (Point G A)}

omit [DecidableEq E] in
theorem crossing {e : E}
    (hK : K ∈ confined D (neighborhood (graph G A hm o ∅)) B)
    (he : e ∈ edgeCut G.paid (Contraction.lift (project G A hm o) K)) :
    ∃ a b, G.paid e = s(a,b) ∧ project G A hm o a ∈ B ∧ project G A hm o a ∉ K ∧
      project G A hm o b ∈ K ∧ (graph G A hm o ∅).Adj (project G A hm o a) (project G A hm o b) := by
  obtain ⟨b,hb,a,ha,hab⟩ := mem_edgeCut.mp he
  have ha' := mt (Contraction.mem_lift _).mpr (mem_compl.mp ha)
  have hb' := (Contraction.mem_lift _).mp hb
  have he' := hab.trans Sym2.eq_swap
  have hadj : (graph G A hm o ∅).Adj (project G A hm o a) (project G A hm o b) := by
    apply project_paid G A hm o ∅
    exact toSimpleGraph_adj.mpr ⟨fun h => ha' (h.symm ▸ hb'),e,
      by rw [Function.comp_apply,he',Sym2.map_mk]⟩
  exact ⟨a,b,he',confined_exits K hK _ hb' _ hadj.symm ha',ha',hb',hadj⟩

omit [DecidableEq E] [Fintype E] in
private theorem choose_heavy (h0 : ∀ e, 0 ≤ x e) (T : Finset E)
    (ht : 1 ≤ ∑ e ∈ T, x e) :
    ∃ e ∈ T, 1 ≤ ((T.filter fun d => 0 < x d).card : ℝ) * x e := by
  let R := T.filter fun d => 0 < x d
  have he : ∑ d ∈ R, x d = ∑ d ∈ T, x d := by
    refine sum_subset (filter_subset _ _) fun d hd h => ?_
    exact le_antisymm (le_of_not_gt fun h' => h (mem_filter.mpr ⟨hd,h'⟩)) (h0 d)
  rw [← he] at ht
  have hn : R.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at ht
    exact one_pos.not_ge ht
  obtain ⟨e,he,hmax⟩ := exists_max_image R x hn
  have hsum : ∑ d ∈ R, x d ≤ ∑ _d ∈ R, x e := sum_le_sum hmax
  rw [sum_const,nsmul_eq_mul] at hsum
  exact ⟨e,(mem_filter.mp he).1,ht.trans hsum⟩

theorem heavy_boundary (ha : A.Nonempty) (h0 : ∀ e, 0 ≤ x e) (hx : G.CutBounds x)
    (hc : ChargeSet (graph G A hm o ∅) (matching G A) none D B)
    (hK : K ∈ confined D (neighborhood (graph G A hm o ∅)) B)
    (gain : gallaiD (graph G A hm o ∅) ∪ B ⊆ gallaiD (graph G A hm o S)) :
    ∃ e ∈ edgeCut G.paid (Contraction.lift (project G A hm o) K),
    ∃ s : ℕ, 1 ≤ (s : ℝ) * x e ∧
      (candidates G A hm o x S).card + s ≤ (candidates G A hm o x ∅).card := by
  let T := edgeCut G.paid (Contraction.lift (project G A hm o) K)
  let R := T.filter fun e => 0 < x e
  obtain ⟨e,he,hmax⟩ := choose_heavy h0 T (confined_paid G A hm o ha hx hc hK)
  refine ⟨e,he,R.card,hmax,?_⟩
  have hdis : Disjoint (candidates G A hm o x S) R := by
    refine disjoint_left.mpr fun d hd hr => ?_
    obtain ⟨_,v,hv,hvd⟩ := (mem_filter.mp hd).2
    obtain ⟨a,b,hd,ha,_,hb,_⟩ := crossing G A hm o hK (mem_filter.mp hr).1
    rw [hd,Sym2.mem_iff] at hvd
    apply (mem_filter.mp hv).2.2
    apply gain
    rcases hvd with rfl | rfl
    · exact mem_union_right _ ha
    · exact mem_union_left _ ((mem_inducedCompFinsets_props _ _
        (hc.components (mem_filter.mp hK).1)).subset hb)
  rw [← card_union_of_disjoint hdis]
  apply card_le_card
  intro d hd
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rcases mem_union.mp hd with h | h
  · obtain ⟨hp,v,hv,hvd⟩ := (mem_filter.mp h).2
    obtain ⟨hf,hn⟩ := (mem_filter.mp hv).2
    exact ⟨hp,v,mem_filter.mpr ⟨mem_univ _,hf,fun h' => hn (gain (mem_union_left _ h'))⟩,hvd⟩
  · obtain ⟨a,b,he,ha,_,_,_⟩ := crossing G A hm o hK (mem_filter.mp h).1
    refine ⟨(mem_filter.mp h).2,a,mem_filter.mpr ⟨mem_univ _,?_,disjoint_right.mp hc.fresh ha⟩,?_⟩
    · exact paired_of_genuine G A hm o (separator_inflexible G A hm o (hc.separator ha))
    · rw [he]; exact Sym2.mem_mk_left ..

end MAP.Endpoint
