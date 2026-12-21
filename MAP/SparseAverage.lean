/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.SparseAverageCore
public import MAP.SparseWindow
public import MAP.SparseChargeCount
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Averaging over finitely many dyadic thresholds

A low-degree vertex can be irregular only on a closed interval of
width at most its singleton excess. Count the samples in that interval,
sum over all vertices and add the geometric bound for small links.
-/

@[expose] public section
noncomputable section
namespace MAP.Sparse

open Finset

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Network V F E} {x : E → ℝ} (hi : G.IsInstance) (hx : G.LPFeasible x)

include hi hx in
/-- The total number of low-degree irregular vertices over n samples. -/
theorem sum_dyadic_N (n : ℕ) :
    ∑ i ∈ range n, (N G x (dyadic i) : ℝ) ≤
      (Fintype.card V : ℝ) + 2 ^ (n + 2) * (2 * excess G x) := by
  classical
  let bad (i : ℕ) (v : V) := v ∈ irregular G x (dyadic i) ∧ degree G x v ≤ 2
  have he (i : ℕ) : (N G x (dyadic i) : ℝ) = ∑ v, if bad i v then 1 else 0 := by
    rw [sum_boole]
    simp only [N,bad]
    congr 2
    ext v
    simp only [mem_filter,mem_univ,true_and]
  have hv (v : V) : (∑ i ∈ range n, if bad i v then (1 : ℝ) else 0) ≤
      1 + 2 ^ (n + 2) * G.excess x v := by
    have hn := G.excess_nonneg hi.1 hx.2 v
    by_cases hd : degree G x v ≤ 2
    · obtain ⟨a,_,ha⟩ := irregular_window hi hx v hd
      rw [sum_boole]
      apply dyadic_window (a := a) hn (filter_subset _ _)
      intro i hi
      exact ha _ (dyadic_pos _) (dyadic_le _) (mem_filter.mp hi).2.1
    · simp only [bad,hd,and_false,ite_false,sum_const_zero]
      positivity
  simp_rw [he]
  rw [sum_comm]
  refine (sum_le_sum (fun v _ => hv v)).trans_eq ?_
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,mul_one,
    sum_vertex_excess G x hi.2.1]

/-- Select a minimum sample. Since n is positive, an additive excess
term divided by n can be bounded by that term itself. -/
private theorem sample_min {u : ℕ → ℝ} {a b : ℝ} (hb : 0 ≤ b) {n : ℕ} (hn : 0 < n)
    (hu : ∑ i ∈ range n, u i ≤ a + b) :
    ∃ i ∈ range n, u i ≤ a / n + b := by
  obtain ⟨i,hi,hu'⟩ := exists_min_image (range n) u ⟨0,mem_range.mpr hn⟩
  have hm := (sum_le_sum hu').trans hu
  rw [sum_const,card_range,nsmul_eq_mul] at hm
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hb' := mul_le_mul_of_nonneg_left hn' hb
  refine ⟨i,hi,?_⟩
  rw [← sub_le_iff_le_add,le_div_iff₀ (by positivity)]
  linarith only [hm,hb']

include hi hx in
/-- The averaging argument returns an index among the first n dyadic thresholds. -/
theorem average_dyadic {n : ℕ} (hn : 0 < n) :
    ∃ i ∈ range n,
      (N G x (dyadic i) : ℝ) + 5 * excess G x / (3 * dyadic i) + 6 * weight x (dyadic i) ≤
      ((Fintype.card V : ℝ) + 12 * (BasicPoint.support x).card) / n +
        10 * (2 : ℝ) ^ (n + 2) * excess G x := by
  have hnn : 0 ≤ ∑ v, G.excess x v :=
    sum_nonneg fun v _ => G.excess_nonneg hi.1 hx.2 v
  rw [sum_vertex_excess G x hi.2.1] at hnn
  have he : 0 ≤ excess G x := by linarith only [hnn]
  let u := fun i => (N G x (dyadic i) : ℝ) + 6 * weight x (dyadic i)
  have hu : ∑ i ∈ range n, u i ≤
      ((Fintype.card V : ℝ) + 12 * (BasicPoint.support x).card) +
        2 ^ (n + 2) * (2 * excess G x) := by
    unfold u
    rw [sum_add_distrib,← mul_sum]
    linarith only [sum_dyadic_N hi hx n,sum_dyadic_weight x n]
  obtain ⟨i,hi',hm⟩ := sample_min (by positivity) hn hu
  refine ⟨i,hi',?_⟩
  have hp := mul_le_mul_of_nonneg_right (dyadic_reciprocal (mem_range.mp hi').le) he
  have hb : 5 * excess G x / (3 * dyadic i) ≤
      2 * (2 : ℝ) ^ (n + 2) * excess G x := by
    have hn' : 0 ≤ (2 : ℝ) ^ (n + 2) * excess G x := by positivity
    rw [one_div] at hp
    rw [div_eq_mul_inv,mul_inv]
    linarith only [hp,hn']
  unfold u at hm
  have hn' : 0 ≤ (2 : ℝ) ^ (n + 2) * excess G x := by positivity
  linarith only [hb,hm,hn']

include hi hx in
/-- There is a sampled threshold whose total error is bounded using only
the support size, vertex count and total excess. -/
theorem average_threshold {n : ℕ} (hn : 0 < n) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 / 4 ∧
      (N G x t : ℝ) + 5 * excess G x / (3 * t) + 6 * weight x t ≤
      ((Fintype.card V : ℝ) + 12 * (BasicPoint.support x).card) / n +
        10 * (2 : ℝ) ^ (n + 2) * excess G x := by
  obtain ⟨i,_,h⟩ := average_dyadic hi hx hn
  exact ⟨dyadic i,dyadic_pos _,dyadic_le _,h⟩

end MAP.Sparse
end
