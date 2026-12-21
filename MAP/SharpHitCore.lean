/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Blocks
public import MAP.SparseCutsCore
import MAP.ForestPaths
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Excess forced by two out of three boundary contacts

Suppose a proper part T of a designated shore S supplies two of the
three medium contacts. The residual shore sees less than 1-t/2 paid
mass going outside S. Adding the inequalities of S and its residual
shore proves that the cut of T has excess strictly greater than t.
This treats a whole free block and a single endpoint in the same way.
-/

@[expose] public section
noncomputable section
namespace MAP.Sparse

open Finset Cslib.Multigraph Cslib.WeightedCut MAP.EvenCuts

variable {V F E : Type} [Fintype F] [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : Network V F E} {x : E → ℝ} {t : ℝ} {A : Finset E} {S T : Finset V}

private theorem cut_diff {I : Type} [Fintype I] [DecidableEq I] (p : I → Sym2 V)
    (hts : T ⊆ S) :
    edgeCut p (S \ T) = (edgeCut p S \ edgeCut p T) ∪ (edgeCut p T \ edgeCut p S) := by
  ext i
  obtain ⟨a,b,he⟩ : ∃ a b, p i = s(a,b) := by
    obtain ⟨a,b⟩ := p i
    exact ⟨a,b,rfl⟩
  have ha : a ∈ T → a ∈ S := @hts a
  have hb : b ∈ T → b ∈ S := @hts b
  simp only [mem_cut_of_eq he,mem_sdiff,mem_union]
  tauto

omit [Fintype E] in
private theorem symm_mass (D B : Finset E) (x : E → ℝ) :
    (∑ e ∈ D, x e) + (∑ e ∈ D \ B ∪ B \ D, x e) =
      (∑ e ∈ B, x e) + 2 * ∑ e ∈ D \ B, x e := by
  have hd : Disjoint (D \ B) (B \ D) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (mem_sdiff.mp h').1
  have hD := sum_sdiff (f := x) (inter_subset_left (s₁ := D) (s₂ := B))
  have hB := sum_sdiff (f := x) (inter_subset_right (s₁ := D) (s₂ := B))
  rw [sdiff_inter_self_left] at hD
  rw [sdiff_inter_self_right] at hB
  rw [sum_union hd]
  linarith only [hD,hB]

theorem Designated.empty_free (hS : Designated G x t A S) :
    edgeCut G.free S = ∅ := card_eq_zero.mp (Nat.eq_zero_of_add_eq_zero_right hS.2.1)

private theorem Designated.rest_mass (hS : Designated G x t A S)
    (hx : G.LPFeasible x) (ht' : t ≤ 1 / 4)
    (hits : 2 ≤ (boundary G x t S ∩ edgeCut G.paid T).card) :
    (∑ e ∈ edgeCut G.paid S \ edgeCut G.paid T, x e) < 1 - t/2 := by
  let R := edgeCut G.paid S \ edgeCut G.paid T
  have hr : (R ∩ medium x t).card ≤ 1 := by
    unfold R
    rw [sdiff_inter_right_comm]
    have h := card_sdiff_add_card_inter (boundary G x t S) (edgeCut G.paid T)
    have h3 := hS.2.2.1
    unfold boundary at *
    omega
  have hm : (∑ e ∈ R ∩ medium x t, x e) ≤ 1 - t := by
    have hu := sum_le_card_nsmul (R ∩ medium x t) x (1 - t)
      (fun e he => (mem_filter.mp (mem_inter.mp he).2).2.2.le)
    rw [nsmul_eq_mul] at hu
    exact hu.trans (mul_le_of_le_one_left (by linarith only [ht']) (by exact_mod_cast hr))
  have hn : edgeCut G.paid S ∩ (large x t ∪ A) = ∅ :=
    card_eq_zero.mp (Nat.eq_zero_of_add_eq_zero_left hS.2.1)
  have hc : (∑ e ∈ R, x e) ≤ (∑ e ∈ R ∩ medium x t, x e) + mass G x t S := by
    have hs : (∑ e ∈ R ∩ small x t, x e) ≤ mass G x t S :=
      sum_le_sum_of_subset_of_nonneg (inter_subset_inter_right sdiff_subset)
        (fun e _ _ => (hx.1 e).1)
    refine le_trans ?_ (add_le_add le_rfl hs)
    rw [← filter_mem_eq_inter,← filter_mem_eq_inter,sum_filter,sum_filter,← sum_add_distrib]
    refine sum_le_sum fun e he => ?_
    have hl : x e < 1 - t := by
      by_contra! h
      have hh := mem_inter.mpr ⟨(mem_sdiff.mp he).1,mem_union_left A
        (show e ∈ large x t from mem_filter.mpr ⟨mem_univ _,h⟩)⟩
      rw [hn] at hh
      exact notMem_empty _ hh
    by_cases hz : 0 < x e
    · by_cases ht : t ≤ x e
      · have hh : e ∈ medium x t := mem_filter.mpr ⟨mem_univ _,ht,hl⟩
        rw [ite_eq_left hh]
        split <;> linarith
      · have hh : e ∈ small x t := mem_filter.mpr ⟨mem_univ _,hz,lt_of_not_ge ht⟩
        rw [ite_eq_left hh]
        split <;> linarith
    · simp [le_antisymm (le_of_not_gt hz) (hx.1 e).1]
  change (∑ e ∈ R, x e) < _
  linarith only [hc,hm,hS.2.2.2]

theorem Designated.force_cut (hS : Designated G x t A S)
    (hx : G.LPFeasible x) (ht' : t ≤ 1 / 4)
    (hT : T ⊂ S) (hits : 2 ≤ (boundary G x t S ∩ edgeCut G.paid T).card) :
    2 + t < ((edgeCut G.free T).card : ℝ) + ∑ e ∈ edgeCut G.paid T, x e := by
  classical
  have hR : IsNonTrivialCut (S \ T) :=
    ⟨sdiff_nonempty.mpr hT.2, fun he => hS.1.2
      (Subset.antisymm (subset_univ _) (he ▸ (sdiff_subset : S \ T ⊆ S)))⟩
  have h1 := hx.2 S hS.1
  have h2 := hx.2 _ hR
  rw [cut_diff G.free hT.1,hS.empty_free,empty_sdiff,sdiff_empty,empty_union,cut_diff G.paid hT.1] at h2
  rw [hS.empty_free,card_empty,Nat.cast_zero] at h1
  linarith only [h1,h2,hS.rest_mass hx ht' hits,symm_mass (edgeCut G.paid S) (edgeCut G.paid T) x]

end MAP.Sparse
