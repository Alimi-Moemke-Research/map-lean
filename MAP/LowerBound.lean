/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.LowerSufficient
public import MAP.LowerOpt
import Mathlib.Tactic.Linarith

/-!
# Theorem 1.2. The exact optima and the limiting integrality gap

The vertex, mandatory edge, and link types are the explicit finite
types of `LowerGraph`. The cost of the LP solution and the size of the
integral set are both attained. The denominator assertion concerns the
entire unique optimum.
-/

@[expose] public section
namespace MAP.Lower

open Finset Cslib.Multigraph

variable {k : ℕ}

theorem fractionalPoint_feasible (k : ℕ) :
    (network k).LPFeasible (fractionalPoint k) :=
  ⟨fractionalPoint_box k,sufficient (fun e => (fractionalPoint_box k e).1)
    (fractionalPoint_rows k) (fractionalPoint_triangles k)⟩

theorem integralSet_feasible (k : ℕ) : (network k).Feasible (integralSet k) :=
  (indicator_feasible _).mp ⟨integralSet_box k,
    sufficient (fun e => (integralSet_box k e).1)
      (integralSet_rows k) (integralSet_triangles k)⟩

theorem instance_ok (hk : 2 ≤ k) : (network k).IsInstance := by
  refine ⟨by rw [card_vertex hk]; omega,free_matching k,?_⟩
  intro S hs
  rw [inter_univ]
  exact (integralSet_feasible k S hs).trans
    (Nat.add_le_add_left (card_le_card inter_subset_left) _)

theorem unique_optimum (hk : 2 ≤ k) {x : Paid k → ℝ} (hx : (network k).LPFeasible x)
    (hc : ∑ e, x e ≤ fractionalCost k) : x = fractionalPoint k := by
  obtain ⟨hf,hg,ht⟩ := fractionalCost_unique hk hx hc
  funext e
  rcases e with (i | j) | ⟨T,c⟩
  · exact hf i
  · exact hg j
  · exact ht T c

/-- Theorem 1.2 for each parameter. The cost functions expand to
`7*k - 3` and `31*k/6 - 19/9 + (-1/2)^k/9`, respectively. -/
theorem exact_family (hk : 2 ≤ k) :
    (network k).IsInstance ∧
    Function.Injective (Sum.elim (network k).free (network k).paid) ∧
    Fintype.card (Vertex k) = 10 * k - 4 ∧
    (∀ v, (incidence (network k).free v).card = 1) ∧
    (network k).Feasible (integralSet k) ∧ (integralSet k).card = integralCost k ∧
    (∀ P, (network k).Feasible P → integralCost k ≤ P.card) ∧
    (network k).LPFeasible (fractionalPoint k) ∧
    (∑ e, fractionalPoint k e) = fractionalCost k ∧
    (∀ x, (network k).LPFeasible x → fractionalCost k ≤ ∑ e, x e) ∧
    (∀ x, (network k).LPFeasible x → (∑ e, x e) = fractionalCost k → x = fractionalPoint k) ∧
    IsLeast {d : ℕ | CommonDenominator (fractionalPoint k) d} (2 ^ k) :=
  ⟨instance_ok hk,simple hk,card_vertex hk,perfect,integralSet_feasible k,integralSet_card hk,
    fun _ => integralCost_le hk,fractionalPoint_feasible k,fractionalPoint_sum hk,
    fun _ => fractionalCost_le hk,fun _ hx hc => unique_optimum hk hx hc.le,
    fractionalPoint_denominator hk⟩

/-- Every smaller ratio fails on arbitrarily large simple instances
with a perfect mandatory matching, even at the unique optimum. -/
theorem gap_witness {c : ℝ} (hc : c < 42 / 31) (n : ℕ) :
    ∃ k ≥ 2, n ≤ Fintype.card (Vertex k) ∧ (network k).IsInstance ∧
      Function.Injective (Sum.elim (network k).free (network k).paid) ∧
      (∀ v, (incidence (network k).free v).card = 1) ∧
      (network k).LPFeasible (fractionalPoint k) ∧
      ∀ P, (network k).Feasible P → c * (∑ e, fractionalPoint k e) < P.card := by
  obtain ⟨k,hk,hc'⟩ := ratio_above hc (n + 2)
  have hk' : 2 ≤ k := by omega
  refine ⟨k,hk',by rw [card_vertex hk']; omega,instance_ok hk',simple hk',perfect,
    fractionalPoint_feasible k,?_⟩
  intro P hp
  rw [fractionalPoint_sum hk']
  have hl := (lt_div_iff₀ (fractionalCost_pos (show 1 ≤ k by omega))).mp hc'
  exact hl.trans_le (by exact_mod_cast integralCost_le hk' hp)

end MAP.Lower
