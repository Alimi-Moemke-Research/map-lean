/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.SparseCore
public import MAP.BasicPointCore
import MAP.ForestPaths
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counting incidences for the sparse support bound

Every paid label contributes at both endpoints. The free matching
occupies twice as many vertices as it has labels, so the vertex count
is at most twice the number of blocks.
-/

@[expose] public section
noncomputable section
namespace MAP.Sparse

open Finset Cslib.Multigraph

variable {V F E : Type} [Fintype F] [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E]
    (G : Network V F E) (x : E → ℝ) (t : ℝ)

omit [Fintype E] [DecidableEq E] in
theorem sum_free_incidence :
    (∑ v, ((incidence G.free v).card : ℝ)) = 2 * Fintype.card F := by
  have he := Network.sum_singletons G.free G.free_loopless (fun _ => (1 : ℝ))
  simpa only [Forest.singleton_cut G.free G.free_loopless,sum_const,nsmul_eq_mul,
    mul_one,card_univ] using he

omit [Fintype E] [DecidableEq E] in
theorem free_card_twice_le (hm : G.FreeMatching) : 2 * Fintype.card F ≤ Fintype.card V := by
  have h : (∑ v, ((incidence G.free v).card : ℝ)) ≤ ∑ _v : V, (1 : ℝ) := by
    refine sum_le_sum fun v _ => ?_
    exact_mod_cast hm v
  rw [sum_free_incidence,sum_const,nsmul_eq_mul,mul_one,card_univ] at h
  exact_mod_cast h

omit [Fintype E] [DecidableEq E] in
theorem m_cast (hm : G.FreeMatching) :
    (m G : ℝ) = (Fintype.card V : ℝ) - Fintype.card F := by
  have h := free_card_twice_le G hm
  exact Nat.cast_sub (by omega)

omit [DecidableEq E] in
theorem sum_vertex_excess (hm : G.FreeMatching) :
    (∑ v, G.excess x v) = 2 * excess G x := by
  rw [G.sum_excess,excess,m_cast G hm]
  ring

omit [Fintype F] in
theorem sum_count (C : Finset E) :
    (∑ v, (count G C v : ℝ)) = 2 * (C.card : ℝ) := by
  have he := Network.sum_singletons G.paid G.paid_loopless
    (fun e => if e ∈ C then (1 : ℝ) else 0)
  simpa only [Forest.singleton_cut G.paid G.paid_loopless,sum_boole,
    filter_mem_eq_inter,univ_inter,count] using he

omit [Fintype F] [Fintype V] in
theorem degree_eq_count (v : V) :
    degree G x v = count G (BasicPoint.support x) v := by
  unfold degree count
  congr 1
  ext e
  simp

omit [Fintype F] in
theorem sum_degree :
    (∑ v, degree G x v) = 2 * (BasicPoint.support x).card := by
  have he := sum_count G (BasicPoint.support x)
  simp_rw [← degree_eq_count G x] at he
  exact_mod_cast he

/-- Twice the support size is the degree sum. Each vertex contributes
at most two incidences in addition to its contribution to P. -/
theorem support_card_nat (hm : G.FreeMatching) :
    2 * (BasicPoint.support x).card ≤ 4 * m G + P G x := by
  have hv := free_card_twice_le G hm
  have hb : (∑ v, degree G x v) ≤ ∑ v, (2 + (degree G x v - 2)) :=
    sum_le_sum fun _ _ => by omega
  rw [sum_degree,sum_add_distrib,sum_const,smul_eq_mul,card_univ] at hb
  unfold m P
  omega

theorem support_card_le (hm : G.FreeMatching) :
    ((BasicPoint.support x).card : ℝ) ≤ 2 * (m G : ℝ) + (P G x : ℝ) / 2 := by
  have h : 2 * ((BasicPoint.support x).card : ℝ) ≤ 4 * (m G : ℝ) + (P G x : ℝ) := by
    exact_mod_cast support_card_nat G x hm
  linarith

/-- Only low-degree irregular vertices need a separate count. -/
theorem irregular_card_le : (irregular G x t).card ≤ P G x + N G x t := by
  let R := irregular G x t
  have h : (R.filter fun v => ¬ degree G x v ≤ 2).card ≤ P G x := by
    let B := R.filter fun v => ¬ degree G x v ≤ 2
    calc
      B.card = ∑ _v ∈ B, (1 : ℕ) := by simp
      _ ≤ ∑ v ∈ B, (degree G x v - 2) := by
        apply sum_le_sum
        intro v hv
        have := (mem_filter.mp hv).2
        omega
      _ ≤ P G x := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have he := card_filter_add_card_filter_not (s := R) (fun v => degree G x v ≤ 2)
  change R.card ≤ P G x + (R.filter fun v => degree G x v ≤ 2).card
  omega

end MAP.Sparse
