/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Caterpillar
public import MAP.LowerGraph
public import MAP.GapFormula
public import MAP.LowerRows
public import MAP.LowerSimple
public import MAP.LowerTriangles
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Objective bounds on the expanded caterpillar

The original links and the internal triangle labels form a partition
of the paid labels. Each part has its own sharp lower bound. If their
sum attains the fractional lower bound, every part must attain its
individual bound, which determines all coordinates.
-/

@[expose] public section
namespace MAP.Lower

open Finset Cslib.Multigraph

variable {k : ℕ}

/-- The zero padding of g at k adds no term to the original cost. -/
theorem sum_paid_cost (x : Paid k → ℝ) :
    (∑ e, x e) = caterpillarCost k (xF x) (xG x) + ∑ T, ∑ c, x (tri T c) := by
  rw [caterpillarCost,sum_add_distrib,sum_range_succ (xG x),
    show xG x k = 0 by simp [xG],add_zero,sum_paid]
  rw [← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range]
  simp only [xF_val,xG_val,Fin.sum_univ_three]

/-- Characteristic vector of a purchase set. -/
def indicator (P : Finset (Paid k)) (e : Paid k) : ℝ := if e ∈ P then 1 else 0

theorem indicator_binary (P : Finset (Paid k)) (e : Paid k) :
    indicator P e = 0 ∨ indicator P e = 1 := by
  unfold indicator
  split <;> simp

theorem sum_indicator_on (P U : Finset (Paid k)) :
    ∑ e ∈ U, indicator P e = ((U ∩ P).card : ℝ) := by
  have he : U.filter (fun e => e ∈ P) = U ∩ P := by ext; simp
  unfold indicator
  rw [← sum_filter,he,sum_const,nsmul_eq_mul,mul_one]

theorem sum_indicator (P : Finset (Paid k)) :
    ∑ e, indicator P e = (P.card : ℝ) := by
  rw [sum_indicator_on,univ_inter]

/-- For a binary vector the fractional and integral cut conditions agree. -/
theorem indicator_feasible (P : Finset (Paid k)) :
    (network k).LPFeasible (indicator P) ↔ (network k).Feasible P := by
  constructor
  · intro h S hs
    have hc := h.2 S hs
    rw [sum_indicator_on] at hc
    exact_mod_cast hc
  · intro h
    refine ⟨fun e => ?_,fun S hs => ?_⟩
    · rcases indicator_binary P e with he | he <;> simp [he]
    rw [sum_indicator_on]
    exact_mod_cast h S hs

/-- Recover a purchase set from any binary vector, preserving its entries. -/
theorem indicator_support {x : Paid k → ℝ} (hb : ∀ e, x e = 0 ∨ x e = 1) :
    indicator (univ.filter fun e => x e = 1) = x := by
  funext e
  rcases hb e with he | he <;> simp [indicator,he]

variable {x : Paid k → ℝ}

/-- The links of every feasible cut vector satisfy both original rows. -/
theorem original_rows (hx : (network k).CutBounds x) :
    CaterpillarRows k (xF x) (xG x) :=
  ⟨by simp [xG],caterpillar_rows hx⟩

theorem original_binary (hb : ∀ e, x e = 0 ∨ x e = 1) :
    CaterpillarBinary k (xF x) (xG x) := by
  intro i hi
  constructor
  · exact (xF_val x ⟨i,Nat.lt_succ_of_le hi⟩).symm ▸ hb (f ⟨i,Nat.lt_succ_of_le hi⟩)
  · by_cases h : i < k
    · exact (xG_val x ⟨i,h⟩).symm ▸ hb (g ⟨i,h⟩)
    · exact .inl (by simp [xG,h])

private theorem sum_const_triangles (hk : 2 ≤ k) (v : ℝ) :
    (∑ _ : Triangle k, v) = v * ((3 * k - 2 : ℕ) : ℝ) := by
  rw [sum_const,card_univ,card_triangle hk,nsmul_eq_mul,mul_comm]

/-- Every feasible fractional vector pays the original optimum plus
at least three halves per triangle. -/
theorem fractionalCost_le (hk : 2 ≤ k) (hx : (network k).LPFeasible x) :
    fractionalCost k ≤ ∑ e, x e := by
  rw [← fractional_formula (show 1 ≤ k by omega),← sum_const_triangles hk,sum_paid_cost]
  refine add_le_add (original_rows hx.2).fractional_lower (sum_le_sum fun T _ => ?_)
  rw [Fin.sum_univ_three]
  exact triangle_weight hx.2 T

/-- The two original link families and each triangle attain their
individual lower bounds whenever the combined bound is attained. -/
theorem fractionalCost_unique (hk : 2 ≤ k) (hx : (network k).LPFeasible x)
    (hc : (∑ e, x e) ≤ fractionalCost k) :
    (∀ i : Fin (k+1), x (f i) = optimalF k i.val) ∧
    (∀ i : Fin k, x (g i) = optimalG k i.val) ∧
    (∀ T c, x (tri T c) = 1 / 2) := by
  have hr := original_rows hx.2
  have ht (T : Triangle k) (_ : T ∈ univ) : (3 : ℝ) / 2 ≤ ∑ c, x (tri T c) := by
    rw [Fin.sum_univ_three]
    exact triangle_weight hx.2 T
  rw [← fractional_formula (show 1 ≤ k by omega),← sum_const_triangles hk,sum_paid_cost] at hc
  have hsum := sum_le_sum ht
  have hp := hr.fractional_unique (by linarith only [hsum,hc])
  refine ⟨fun i => (xF_val x i).symm.trans (hp i.val (by omega)).1,
    fun i => (xG_val x i).symm.trans (hp i.val (by omega)).2,?_⟩
  have he := le_antisymm hsum (by linarith only [hr.fractional_lower,hc])
  intro T
  have hT := ((sum_eq_sum_iff_of_le ht).mp he T (mem_univ _)).symm
  rw [Fin.sum_univ_three] at hT
  exact (triangle_weight_eq hx.2 T).mp hT

/-- A binary solution pays at least two links per triangle. -/
theorem integralCost_le_binary (hk : 2 ≤ k) (hx : (network k).CutBounds x)
    (hb : ∀ e, x e = 0 ∨ x e = 1) :
    (integralCost k : ℝ) ≤ ∑ e, x e := by
  rw [← integral_formula_real (show 1 ≤ k by omega),← sum_const_triangles hk,sum_paid_cost]
  refine add_le_add ((original_rows hx).integral_lower (original_binary hb))
    (sum_le_sum fun T _ => ?_)
  rw [Fin.sum_univ_three]
  exact triangle_binary hx hb T

/-- Integral lower bound for every feasible purchase set. -/
theorem integralCost_le (hk : 2 ≤ k) {P : Finset (Paid k)} (hp : (network k).Feasible P) :
    integralCost k ≤ P.card := by
  have hc := integralCost_le_binary hk ((indicator_feasible P).mpr hp).2 (indicator_binary P)
  rw [sum_indicator] at hc
  exact_mod_cast hc

/-- The lower bound forces the denominator at every optimal solution. -/
theorem denominator_of_fractionalCost (hk : 2 ≤ k) (hx : (network k).LPFeasible x)
    (hc : (∑ e, x e) ≤ fractionalCost k) :
    IsLeast {d : ℕ | CommonDenominator x d} (2 ^ k) := by
  obtain ⟨hf,hg,ht⟩ := fractionalCost_unique hk hx hc
  exact least_common_denominator_paid (by omega) hf hg ht

end MAP.Lower
