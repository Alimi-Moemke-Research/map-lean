/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Half
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Residual cut demands with reserved copies

The cost guarantee from Jain's theorem is an explicit hypothesis. We
derive two useful consequences. The chosen labels may be restricted to
the positive support, and any prescribed integral multiplicity can be
implemented by distinct mandatory labels.
-/

@[expose] public section
namespace MAP.Residual

open Finset Cslib.Multigraph Cslib.WeightedCut

/-- The factor-two guarantee for a common integral demand and positive
costs on the optional labels. The mandatory graph is arbitrary. -/
def Jain (k : ℕ) : Prop :=
  ∀ (V F E : Type) [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq F] [DecidableEq E] (G : Network V F E) (y c : E → ℝ),
    (∀ e, 0 ≤ y e ∧ y e ≤ 1) →
    (∀ S, IsNonTrivialCut S →
      (k : ℝ) ≤ ((edgeCut G.free S).card : ℝ) + ∑ e ∈ edgeCut G.paid S, y e) →
    (∀ e, 0 < c e) →
    ∃ P : Finset E, (∑ e ∈ P, c e) ≤ 2 * ∑ e, c e * y e ∧
      ∀ S, IsNonTrivialCut S → k ≤ (edgeCut G.free S).card + (edgeCut G.paid S ∩ P).card

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq F] [DecidableEq E] {k : ℕ}
    (G : Network V F E)

/-- On a zero coordinate, set the cost above the entire budget.
The fractional objective stays unchanged. -/
theorem Jain.support (hj : Jain k) (y c : E → ℝ) (hy : ∀ e, 0 ≤ y e ∧ y e ≤ 1)
    (hs : ∀ S, IsNonTrivialCut S →
      (k : ℝ) ≤ ((edgeCut G.free S).card : ℝ) + ∑ e ∈ edgeCut G.paid S, y e)
    (hc : ∀ e, 0 < c e) :
    ∃ P : Finset E, (∀ e ∈ P, 0 < y e) ∧ (∑ e ∈ P, c e) ≤ 2 * ∑ e, c e * y e ∧
      ∀ S, IsNonTrivialCut S → k ≤ (edgeCut G.free S).card + (edgeCut G.paid S ∩ P).card := by
  let B := 2 * ∑ e, c e * y e
  have hb : 0 ≤ B := mul_nonneg (by norm_num)
    (sum_nonneg fun e _ => mul_nonneg (hc e).le (hy e).1)
  let d (e : E) := if y e = 0 then B + 1 else c e
  have hd (e : E) : 0 < d e := by
    unfold d
    split
    · exact add_pos_of_nonneg_of_pos hb zero_lt_one
    · exact hc e
  have he (e : E) : d e * y e = c e * y e := by
    by_cases h : y e = 0 <;> simp [d,h]
  obtain ⟨P,hP,hcut⟩ := hj _ _ _ G y d hy hs hd
  simp_rw [he] at hP
  have hp (e : E) (h : e ∈ P) : 0 < y e := by
    apply lt_of_le_of_ne (hy e).1
    intro hz
    have hl : d e ≤ B := (single_le_sum (f := d) (fun i _ => (hd i).le) h).trans hP
    unfold d at hl
    rw [ite_eq_left hz.symm] at hl
    linarith
  refine ⟨P,hp,?_,hcut⟩
  have heq : ∑ e ∈ P, d e = ∑ e ∈ P, c e :=
    sum_congr rfl fun e h => ite_eq_right (hp e h).ne'
  rwa [heq] at hP

/-- The auxiliary mandatory labels are copies of both original label
types. The original paid labels remain available once each. -/
def copies (a : F → ℕ) (b : E → ℕ) :
    Network V (Σ i : F ⊕ E, Fin (Sum.elim a b i)) E where
  free i := Half.ends G i.1
  paid := G.paid
  free_loopless := by
    rintro ⟨f|e,_⟩
    · exact G.free_loopless f
    · exact G.paid_loopless e
  paid_loopless := G.paid_loopless

variable (a : F → ℕ) (b : E → ℕ)

theorem copies_cut (S : Finset V) :
    (edgeCut (copies G a b).free S).card =
      (∑ f ∈ edgeCut G.free S, a f) + ∑ e ∈ edgeCut G.paid S, b e := by
  let r := Sum.elim a b
  have he : (edgeCut (copies G a b).free S).card =
      ∑ i : Σ j : F ⊕ E, Fin (r j), if i.1 ∈ edgeCut (Half.ends G) S then 1 else 0 := by
    rw [sum_boole,Nat.cast_id]
    congr 1
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_edgeCut,copies]
  rw [he,Fintype.sum_sigma]
  trans ∑ i, if i ∈ edgeCut (Half.ends G) S then r i else 0
  · refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ edgeCut (Half.ends G) S <;> simp [hi]
  · rw [sum_ite_mem,univ_inter,Half.cut_ends,sum_disjSum]
    simp only [r,Sum.elim_inl,Sum.elim_inr]

/-- Apply the residual guarantee in the presence of arbitrary reserved
free and paid copies. Labels with zero residual value are never bought. -/
theorem Jain.reserve (hj : Jain k) (y c : E → ℝ) (hy : ∀ e, 0 ≤ y e ∧ y e ≤ 1)
    (hs : ∀ S, IsNonTrivialCut S →
      (k : ℝ) ≤ (∑ f ∈ edgeCut G.free S, (a f : ℝ)) +
        (∑ e ∈ edgeCut G.paid S, (b e : ℝ)) + ∑ e ∈ edgeCut G.paid S, y e)
    (hc : ∀ e, 0 < c e) :
    ∃ P : Finset E, (∀ e ∈ P, 0 < y e) ∧ (∑ e ∈ P, c e) ≤ 2 * ∑ e, c e * y e ∧
      ∀ S, IsNonTrivialCut S → k ≤ (∑ f ∈ edgeCut G.free S, a f) +
        (∑ e ∈ edgeCut G.paid S, b e) + (edgeCut G.paid S ∩ P).card := by
  have hcut : ∀ S, IsNonTrivialCut S →
      (k : ℝ) ≤ ((edgeCut (copies G a b).free S).card : ℝ) +
        ∑ e ∈ edgeCut (copies G a b).paid S, y e := by
    intro S hS
    rw [copies_cut,Nat.cast_add,Nat.cast_sum,Nat.cast_sum]
    exact hs S hS
  obtain ⟨P,hP,hcost,hk⟩ := hj.support (copies G a b) y c hy hcut hc
  refine ⟨P,hP,hcost,fun S hS => ?_⟩
  have hh := hk S hS
  rw [copies_cut] at hh
  exact hh

end MAP.Residual
