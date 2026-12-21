/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.RevLowerWeights
public import MAP.RevLowerStars
public import MAP.LowerOpt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Section 7 on the matching network

The star characterization supplies the two feasible points. Pairing
zeros with their predecessors gives the integral optimum. The backwards
multipliers give the weighted LP bound and uniqueness at unit weights.
-/

@[expose] public section
namespace MAP.Lower
open Finset Cslib.Multigraph

variable {k : ℕ}

/-- A zero row is paired with its predecessor, whose two entries must
both be one. The indicator z records which rows need such a partner. -/
theorem CaterpillarRows.pairing_lower {a b : ℕ → ℝ} (hr : CaterpillarRows k a b)
    (hb : CaterpillarBinary k a b) : (k : ℝ) + 1 ≤ caterpillarCost k a b := by
  let z (i : ℕ) : ℝ := if a i + b i = 0 then 1 else 0
  have hz : z 0 = 0 := ite_eq_right (by linarith only [hr.2.1])
  have unit (i : ℕ) (hi : i ≤ k) : 1 ≤ (a i + b i) + z i := by
    obtain ⟨ha,hb'⟩ := hb i hi
    rcases ha with ha|ha <;> rcases hb' with h|h <;> norm_num [z,ha,h]
  have pay (i : ℕ) (hi : i ∈ range k) : 1 + z (i+1) ≤ (a i + b i) + z i := by
    obtain ⟨ha,hb'⟩ := hr.2.2 i (mem_range.mp hi)
    by_cases h : a (i+1) + b (i+1) = 0
    · have h0 : 0 ≤ z i := by unfold z; split <;> norm_num
      rw [show z (i+1) = 1 from ite_eq_left h]
      linarith only [ha,hb',h,h0]
    · rw [show z (i+1) = 0 from ite_eq_right h,add_zero]
      exact unit i (mem_range.mp hi).le
  have h := sum_le_sum pay
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one] at h
  have he : (∑ i ∈ range k, z (i+1)) = (∑ i ∈ range k, z i) + z k := by
    rw [← sum_range_succ, sum_range_succ',hz,add_zero]
  rw [caterpillarCost,sum_range_succ]
  linarith only [h,he,unit k le_rfl]

namespace Revised

theorem fractionalPoint_feasible (k : ℕ) :
    (network k).LPFeasible (fractionalPoint k) :=
  (lp_iff_rows _).mpr ⟨fractionalPoint_box k,fractionalPoint_rows k,fractionalPoint_triangles k⟩

theorem integralSet_feasible (k : ℕ) : (network k).Feasible (integralSet k) :=
  (feasible_iff_rows _).mpr ⟨integralSet_rows k,integralSet_triangles k⟩

theorem instance_ok (hk : 2 ≤ k) : (network k).IsInstance := by
  refine ⟨by rw [card_vertex hk]; omega,free_matching k,?_⟩
  intro S hs
  rw [inter_univ]
  exact (integralSet_feasible k S hs).trans
    (Nat.add_le_add_left (card_le_card inter_subset_left) _)

/-- Weight the original links at each index equally, retaining unit
cost on the triangle edges. -/
noncomputable def weightedCost (w : ℕ → ℝ) (x : Paid k → ℝ) :=
  (∑ i ∈ range (k+1), w i * (xF x i + xG x i)) + ∑ T, ∑ c, x (tri T c)

theorem unit_cost (x : Paid k → ℝ) : weightedCost (fun _ => 1) x = ∑ e, x e := by
  rw [sum_paid_cost]
  simp only [weightedCost,one_mul,caterpillarCost]

theorem weighted_optimum {w : ℕ → ℝ} (hw : ∀ i ≤ k, 1/2 ≤ w i ∧ w i ≤ 1)
    {x : Paid k → ℝ} (hx : (network k).LPFeasible x) :
    weightedCost w (fractionalPoint k) ≤ weightedCost w x := by
  apply add_le_add
  · refine le_trans (le_of_eq ?_) ((original_rows hx.2).weighted_optimum hw)
    refine sum_congr rfl fun i hi => ?_
    rw [xF_fractionalPoint (Nat.le_of_lt_succ (mem_range.mp hi)),xG_fractionalPoint]
  · refine sum_le_sum fun T _ => ?_
    rw [Fin.sum_univ_three,Fin.sum_univ_three]
    simp only [fractionalPoint_tri]
    linarith only [triangle_weight hx.2 T]

theorem fractionalCost_le (hk : 2 ≤ k) {x : Paid k → ℝ} (hx : (network k).LPFeasible x) :
    fractionalCost k ≤ ∑ e, x e := by
  have he := weighted_optimum (w := fun _ => 1) (by intro i hi; norm_num) hx
  rwa [unit_cost,unit_cost,fractionalPoint_sum hk] at he

theorem integralCost_le (hk : 2 ≤ k) {P : Finset (Paid k)} (hp : (network k).Feasible P) :
    integralCost k ≤ P.card := by
  have hx := ((indicator_feasible P).mpr hp).2
  have hb := indicator_binary P
  have h : (integralCost k : ℝ) ≤ ∑ e, indicator P e := by
    rw [← integral_formula_real (show 1 ≤ k by omega),sum_paid_cost]
    refine add_le_add ((original_rows hx).pairing_lower (original_binary hb)) ?_
    have ht (T : Triangle k) (_ : T ∈ univ) : (2:ℝ) ≤ ∑ c, indicator P (tri T c) := by
      rw [Fin.sum_univ_three]
      exact triangle_binary hx hb T
    have hs := sum_le_sum ht
    rwa [sum_const,card_univ,card_triangle hk,nsmul_eq_mul,mul_comm] at hs
  rw [sum_indicator] at h
  exact_mod_cast h

theorem unique_optimum (hk : 2 ≤ k) {x : Paid k → ℝ} (hx : (network k).LPFeasible x)
    (hc : ∑ e, x e ≤ fractionalCost k) : x = fractionalPoint k := by
  have hr := original_rows hx.2
  have ht (T : Triangle k) (_ : T ∈ univ) : (3 : ℝ) / 2 ≤ ∑ c, x (tri T c) := by
    rw [Fin.sum_univ_three]
    exact triangle_weight hx.2 T
  have hsum := sum_le_sum ht
  have hs : (∑ _ : Triangle k, (3:ℝ)/2) = 3/2 * ((3 * k - 2 : ℕ) : ℝ) := by
    rw [sum_const,card_univ,card_triangle hk,nsmul_eq_mul,mul_comm]
  rw [← fractional_formula (show 1 ≤ k by omega),← hs,sum_paid_cost] at hc
  have hrow := hr.reverse_unique (by linarith only [hsum,hc])
  have he := le_antisymm hsum (by linarith only [hr.reverse_lower,hc])
  funext e
  rcases e with (i | j) | ⟨T,c⟩
  · exact (xF_val x i).symm.trans (hrow i.val (by omega)).1
  · exact (xG_val x j).symm.trans (hrow j.val (by omega)).2
  · have hT := ((sum_eq_sum_iff_of_le ht).mp he T (mem_univ _)).symm
    rw [Fin.sum_univ_three] at hT
    exact (triangle_weight_eq hx.2 T).mp hT c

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

end Revised
end MAP.Lower
