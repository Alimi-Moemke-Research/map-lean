/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.SparseChargeCount
public import MAP.SparseCuts
public import MAP.SparseRegion
public import MAP.LaminarCharge
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Appendix D. Counting promotions

Each irregular vertex contributes two units. In addition every block
contributes a third of a unit, split equally between its vertices, and
each vertex contributes its excess divided by the threshold.
-/

@[expose] public section
noncomputable section
namespace MAP.Sparse

open Finset MAP.Laminar Cslib.Multigraph

variable {V F E : Type} [Fintype F] [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E]
    (G : Network V F E) (x : E → ℝ) (t : ℝ)

def units (v : V) : ℕ := 2 - (incidence G.free v).card

def allowance (v : V) : ℝ :=
  (if v ∈ irregular G x t then 2 else 0) + (units G v : ℝ) / 6 + G.excess x v / t

theorem allowance_sum (R : Finset V) :
    ∑ v ∈ R, allowance G x t v = 2 * ((R ∩ irregular G x t).card : ℝ) +
      ((∑ v ∈ R, units G v : ℕ) : ℝ) / 6 + (∑ v ∈ R, G.excess x v) / t := by
  simp only [allowance,sum_add_distrib,div_eq_mul_inv,← sum_mul,← sum_filter,filter_mem_eq_inter,
    sum_const,nsmul_eq_mul,Nat.cast_sum]
  ring

omit [Fintype E] [DecidableEq E] in
theorem sum_units (hm : G.FreeMatching) : (∑ v, (units G v : ℝ)) = 2 * (m G : ℝ) := by
  have he (v : V) : (units G v : ℝ) = 2 - ((incidence G.free v).card : ℝ) := by
    rw [units,Nat.cast_sub (le_trans (hm v) (by decide)),Nat.cast_ofNat]
  simp only [he,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,sum_free_incidence,m_cast G hm]
  ring

theorem allowance_total (hm : G.FreeMatching) :
    ∑ v, allowance G x t v ≤ (m G : ℝ) / 3 +
      2 * ((P G x : ℝ) + N G x t) + 2 * excess G x / t := by
  have hc : ((irregular G x t).card : ℝ) ≤ (P G x : ℝ) + N G x t := by
    exact_mod_cast irregular_card_le G x t
  rw [allowance_sum,univ_inter,Nat.cast_sum,sum_units G hm,sum_vertex_excess G x hm]
  linarith

variable {G x t} (hi : G.IsInstance) (hx : G.LPFeasible x) (ht : 0 < t)
    (ht' : t ≤ 1 / 4) {A : Finset E}

include hi hx ht in
theorem allowance_nonneg (v : V) : 0 ≤ allowance G x t v := by
  refine add_nonneg (add_nonneg ?_ (div_nonneg (Nat.cast_nonneg _) (by norm_num)))
    (div_nonneg (G.excess_nonneg hi.1 hx.2 v) ht.le)
  split <;> norm_num

include hi hx ht in
theorem allowance_irregular {S : Finset V} (hs : (S ∩ irregular G x t).Nonempty) :
    2 ≤ ∑ v ∈ S, allowance G x t v := by
  obtain ⟨v,hv⟩ := hs
  obtain ⟨hS,hv⟩ := mem_inter.mp hv
  apply le_trans _ (single_le_sum (f := allowance G x t)
    (fun u _ => allowance_nonneg hi hx ht u) hS)
  rw [allowance,ite_eq_left hv]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right
    (div_nonneg (Nat.cast_nonneg _) (by norm_num))) (div_nonneg (G.excess_nonneg hi.1 hx.2 v) ht.le)

include hi hx ht ht' in
/-- The charge estimate applies to any laminar family of designated
marks whose parent and child boundaries are disjoint. -/
theorem marked_bound {M : Finset (Finset V)} (hl : IsLaminar M)
    (hm : ∀ S ∈ M, Designated G x t A S)
    (hd : ∀ S ∈ M, ∀ T ∈ children M S, Disjoint (boundary G x t S) (boundary G x t T)) :
    (M.card : ℝ) ≤ (m G : ℝ) / 3 + 2 * ((P G x : ℝ) + N G x t) + 2 * excess G x / t := by
  refine le_trans ?_ (allowance_total G x t hi.2.1)
  apply card_le_charge hl (fun S hS => (hm S hS).1.1) (allowance_nonneg hi hx ht)
  · exact fun S hS => allowance_irregular hi hx ht (hm S hS).has_irregular
  intro S hS T hT
  have hc := (hm S hS).region (hm T (children_subset M S hT)) hi hx ht ht'
      (child_ssubset hT) (hd S hS T hT)
  have he : 0 ≤ (∑ v ∈ S \ T, G.excess x v) / t :=
    div_nonneg (sum_nonneg fun v _ => G.excess_nonneg hi.1 hx.2 v) ht.le
  rcases hc with bad | blocks | high
  · exact le_trans (by norm_num) (allowance_irregular hi hx ht bad)
  · rw [allowance_sum]
    have h6 : (6 : ℝ) ≤ ((∑ v ∈ S \ T, units G v : ℕ) : ℝ) := by
      unfold units
      exact_mod_cast blocks
    linarith only [h6,he,Nat.cast_nonneg (α := ℝ) ((S \ T) ∩ irregular G x t).card]
  · rw [allowance_sum]
    exact le_add_of_nonneg_of_le (by positivity) ((one_le_div ht).mpr high)

include hi hx ht ht' in
theorem hit_bound (h3 : AtThree G x t A) :
    ∃ Z ⊆ medium x t, (∀ S, Designated G x t A S → (boundary G x t S ∩ Z).Nonempty) ∧
      (Z.card : ℝ) ≤ (m G : ℝ) / 3 + 2 * ((P G x : ℝ) + N G x t) + 2 * excess G x / t := by
  obtain ⟨M,hl,hm,hd,Z,hz,hcard,hh⟩ :=
    mark_designated h3 (Fintype.card_pos_iff.mp (by have := hi.1; omega))
  exact ⟨Z,hz,hh,(Nat.cast_le.mpr hcard).trans (marked_bound hi hx ht ht' hl hm hd)⟩

end MAP.Sparse
