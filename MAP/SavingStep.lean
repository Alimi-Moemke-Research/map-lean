/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.SeparatorChoice
public import MAP.ConfinedCycle
public import MAP.CycleBuy
public import MAP.SavingAlgebra
public import MAP.Merge
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# A single cycle purchase in Appendix B -/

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

omit [DecidableEq E] in
/-- The accounting only needs an internalized link of sufficient mass.
The matching algorithm can choose any valid alternating component. -/
theorem saving_step_cost (a : ℝ) (h0 : ∀ e, 0 ≤ x e)
    {j : F} {C : Finset G.Block} {e : E} {s : ℕ} {v w : V}
    (he' : G.paid e = s(v,w)) (hvC : G.blockOf hm v ∈ C) (hwC : G.blockOf hm w ∈ C)
    (hs : 1 ≤ (s : ℝ) * x e)
    (hcount : (candidates G A hm o x {j}).card + s ≤ (candidates G A hm o x ∅).card) :
    (∑ e : Contraction.Live G.paid (G.merge hm C), x e.val) + 2 * a +
        a ^ 2 * (candidates G A hm o x {j}).card ≤
      (∑ e, x e) + a ^ 2 * (candidates G A hm o x ∅).card := by
  let q := G.merge hm C
  have heq : ((G.paid e).map q).IsDiag := by
    rw [he',Sym2.map_mk,Sym2.mk_isDiag_iff]
    exact ((G.merge_none hm C).mpr hvC).trans ((G.merge_none hm C).mpr hwC).symm
  have hmass : (∑ e : Contraction.Live G.paid q, x e.val) + x e ≤ ∑ e, x e := by
    rw [← Contraction.sum_project_add_internal G.paid q x]
    refine add_le_add le_rfl ?_
    exact single_le_sum (f := fun i : {i // ((G.paid i).map q).IsDiag} => x i.val)
      (fun i _ => h0 i.val) (mem_univ ⟨e,heq⟩)
  have hs' : 0 < (s : ℝ) := by
    by_contra! h
    exact one_pos.not_ge (hs.trans (mul_nonpos_of_nonpos_of_nonneg h (h0 e)))
  have ht := Saving.tangent (a := a) hs' hs
  have hc : ((candidates G A hm o x {j}).card : ℝ) + s ≤ (candidates G A hm o x ∅).card :=
    by exact_mod_cast hcount
  linarith only [hmass,ht,mul_le_mul_of_nonneg_left hc (sq_nonneg a)]

/-- The factor 2 accounts for the two endpoints of a free pair. The
parameter a is common to all iterations. The last inequality records both
the mass removed by the contraction and the newly ineligible labels. -/
theorem saving_step (a : ℝ) (hi : G.IsInstance) (ha : A.Nonempty)
    (h0 : ∀ e, 0 ≤ x e) (hx : G.CutBounds x)
    (hn : ¬ IsFactorCritical (graph G A hm o ∅)) :
    ∃ (j : F) (C : Finset G.Block) (P : Finset E), Sum.inl j ∈ C ∧ Disjoint A C ∧
      G.GoodOn hm C P ∅ ∧ P.card ≤ C.card ∧
      remaining G A hm o x {j} + 2 ≤ remaining G A hm o x ∅ ∧
      (∑ e : Contraction.Live G.paid (G.merge hm C), x e.val) + 2 * a +
        a ^ 2 * (candidates G A hm o x {j}).card ≤
      (∑ e, x e) + a ^ 2 * (candidates G A hm o x ∅).card := by
  obtain ⟨D,B,hch,K,hK,b,hb,u,hu,hbu,j,hj,gain⟩ :=
    separator_choice G A hm o ha hi.2.2 hn
  obtain ⟨e,he,s,hs,hcount⟩ := heavy_boundary G A hm o ha h0 hx hch hK gain
  obtain ⟨v,w,he',_,hv,hw,hadj⟩ := crossing G A hm o hK he
  obtain ⟨T,N,hbT,hnT,hcl,hN,hcov,hN',hconn⟩ :=
    hch.confined_cycle (matching_ok G A hm o ∅) (matching_card G A)
      (matching_misses_root G A) hK hb hu hbu hw hv hadj
  obtain ⟨C,P,hjC,hd,hvC,hwC,hgood,hpaid⟩ :=
    cycle_buy hbT hj hnT hcl hN hcov hN' hconn he' rfl rfl
  refine ⟨j,C,P,hjC,hd,hgood,hpaid,remaining_drop G A hm o hi.1 ha h0 hx hch gain,?_⟩
  exact saving_step_cost G A hm o x a h0 he' hvC hwC hs hcount

end MAP.Endpoint
