/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.JoinExtract
public import MAP.JoinDominant
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A T-join costing at most the value of an odd-cut vector

Capping at one preserves all odd-cut constraints. The distribution of
hitting sets assigns positive mass only to subsets of the support.
A cheapest outcome contains a join of no greater cost.
-/

@[expose] public section
noncomputable section
namespace MAP.Join

open Finset Cslib.Multigraph
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : E → Sym2 V) (T : Finset V) (x c : E → ℝ)

theorem cost_of_law (hl : HasLaw G T x) (hc : ∀ e, 0 ≤ c e) :
    ∃ J : Finset E, IsJoin G T J ∧ (∀ e ∈ J, 0 < x e) ∧
      (∑ e ∈ J, c e) ≤ ∑ e, c e * x e := by
  obtain ⟨I,s,μ,L,h⟩ := hl
  have hn : s.Nonempty := by
    by_contra hb
    have hh := h.total
    rw [not_nonempty_iff_eq_empty.mp hb,sum_empty] at hh
    exact zero_ne_one hh
  have he : (∑ i ∈ s, μ i * ∑ e ∈ L i, c e) = ∑ i ∈ s, μ i * (∑ e, c e * x e) := by
    calc
      _ = ∑ i ∈ s, ∑ e, (if e ∈ L i then μ i else 0) * c e := by
        simp only [ite_mul,zero_mul,sum_ite_mem,univ_inter,mul_sum]
      _ = ∑ e, c e * x e := by
        rw [sum_comm]
        exact sum_congr rfl fun e _ => by rw [← sum_mul,h.marginal,mul_comm]
      _ = _ := by rw [← sum_mul,h.total,one_mul]
  obtain ⟨i,hi,hle⟩ := exists_le_of_sum_le hn he.le
  obtain ⟨J,hj,hpar⟩ := extract G T _ (h.feasible i hi)
  refine ⟨J,hpar,?_,(sum_le_sum_of_subset_of_nonneg hj (fun e _ _ => hc e)).trans
    (le_of_mul_le_mul_left hle (h.pos i hi))⟩
  intro e he
  rw [← h.marginal e]
  refine sum_pos' ?_ ⟨i,hi,by rw [ite_eq_left (hj he)]; exact h.pos i hi⟩
  intro k hk
  split
  · exact (h.pos k hk).le
  · exact le_rfl

theorem clip (hx : ∀ e, 0 ≤ x e) (hs : Safe G T x) : Safe G T (fun e => min (x e) 1) := by
  intro S ho
  by_cases h : ∀ e ∈ edgeCut G S, x e ≤ 1
  · exact (hs S ho).trans (sum_le_sum fun e he => le_min le_rfl (h e he))
  push Not at h
  obtain ⟨e,he,hlt⟩ := h
  exact (le_min hlt.le le_rfl).trans (single_le_sum
    (f := fun i => min (x i) 1) (fun i _ => le_min (hx i) zero_le_one) he)

/-- The nonnegative T-join dominant for arbitrary labelled multigraphs.
The returned join uses only labels of positive fractional weight. -/
theorem cost (hT : T.card % 2 = 0) (hx : ∀ e, 0 ≤ x e)
    (hs : Safe G T x) (hc : ∀ e, 0 ≤ c e) :
    ∃ J : Finset E, IsJoin G T J ∧ (∀ e ∈ J, 0 < x e) ∧
      (∑ e ∈ J, c e) ≤ ∑ e, c e * x e := by
  obtain ⟨J,hj,hpos,hle⟩ := cost_of_law G T _ c (exists_law G T _ hT
    (fun e => ⟨le_min (hx e) zero_le_one,min_le_right _ _⟩) (clip G T x hx hs)) hc
  exact ⟨J,hj,fun e he => (hpos e he).trans_le (min_le_left _ _),
    hle.trans (sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (hc e))⟩

end MAP.Join
