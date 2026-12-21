/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CslibFrontier.Foundations.Combinatorics.Multigraph
public import CslibFrontier.Foundations.Combinatorics.WeightedCut
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Labelled edges and the cut relaxation

F and E are label types, not sets of unordered pairs. Two distinct labels
may have the same endpoints. The matching condition on the free labels
is separate so that the half-integral theorem can use the same definitions.
-/

@[expose] public section
namespace MAP
open Finset Cslib.Multigraph Cslib.WeightedCut

structure Network (V F E : Type) where
  free : F → Sym2 V
  paid : E → Sym2 V
  free_loopless : ∀ f, ¬ (free f).IsDiag
  paid_loopless : ∀ e, ¬ (paid e).IsDiag

namespace Network
variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : Network V F E)

def FreeMatching : Prop :=
  ∀ v : V, (incidence G.free v).card ≤ 1

/-- Each paid label can be purchased at most once. -/
def Feasible (P : Finset E) : Prop :=
  ∀ S : Finset V, IsNonTrivialCut S →
    2 ≤ (edgeCut G.free S).card + (edgeCut G.paid S ∩ P).card

def CutBounds (x : E → ℝ) : Prop :=
  ∀ S : Finset V, IsNonTrivialCut S →
    2 ≤ ((edgeCut G.free S).card : ℝ) + ∑ e ∈ edgeCut G.paid S, x e

def LPFeasible (x : E → ℝ) : Prop :=
  (∀ e, 0 ≤ x e ∧ x e ≤ 1) ∧ G.CutBounds x

/-- A specification of one output. An algorithm must supply P from G alone. -/
def GoodOutput (P : Finset E) : Prop :=
  G.Feasible P ∧ ∀ x : E → ℝ, G.LPFeasible x → 2 * (P.card : ℝ) ≤ 3 * ∑ e, x e

/-- Validity for the complete input, including a nonperfect or empty matching. -/
def IsInstance : Prop :=
  2 ≤ Fintype.card V ∧ G.FreeMatching ∧ G.Feasible univ

/-- Each singleton cut contributes a nonnegative amount of slack. -/
def excess (x : E → ℝ) (v : V) : ℝ :=
  ((edgeCut G.free {v}).card : ℝ) + (∑ e ∈ edgeCut G.paid {v}, x e) - 2

omit [DecidableEq E] in
theorem excess_nonneg {x : E → ℝ} (n : 2 ≤ Fintype.card V)
    (hx : G.CutBounds x) (v : V) : 0 ≤ G.excess x v :=
  sub_nonneg.mpr (hx {v} (isNonTrivialCut_singleton n v))

/-- The box constraints ensure two distinct crossing labels on the support. -/
theorem support_feasible {x : E → ℝ} (hx : G.LPFeasible x) :
    G.Feasible (univ.filter fun e => 0 < x e) := by
  intro S hS
  let T := edgeCut G.paid S
  let P := univ.filter fun e => 0 < x e
  have hsum : ∑ e ∈ T, x e ≤ ((T ∩ P).card : ℝ) := by
    calc
      ∑ e ∈ T, x e = ∑ e ∈ T ∩ P, x e := by
        symm
        apply sum_subset inter_subset_left
        intro e he h
        have hle : x e ≤ 0 := le_of_not_gt fun hpos =>
          h (mem_inter.mpr ⟨he, mem_filter.mpr ⟨mem_univ _, hpos⟩⟩)
        exact le_antisymm hle (hx.1 e).1
      _ ≤ ∑ _e ∈ T ∩ P, (1 : ℝ) := sum_le_sum fun e _ => (hx.1 e).2
      _ = _ := by simp
  have hreal : (2 : ℝ) ≤ ((edgeCut G.free S).card : ℝ) + ((T ∩ P).card : ℝ) :=
    (hx.2 S hS).trans (add_le_add_right hsum _)
  exact_mod_cast hreal

/-- Summing the singleton cuts counts each labelled edge exactly twice. -/
theorem sum_singletons {I : Type} [Fintype I] (ends : I → Sym2 V)
    (hloop : ∀ i, ¬ (ends i).IsDiag) (x : I → ℝ) :
    (∑ v : V, ∑ i ∈ edgeCut ends {v}, x i) = 2 * ∑ i, x i := by
  classical
  unfold edgeCut
  simp only [sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨a, b, hab⟩ : ∃ a b, ends i = s(a, b) := by
    obtain ⟨a, b⟩ := ends i
    exact ⟨a, b, rfl⟩
  have hne : a ≠ b := by simpa [hab, Sym2.mk_isDiag_iff] using hloop i
  have hcross : ∀ v : V, (∃ u ∈ ({v} : Finset V), ∃ w ∈ ({v} : Finset V)ᶜ,
      ends i = s(u, w)) ↔ v ∈ ({a,b} : Finset V) := by
    intro v
    simp only [mem_singleton, exists_eq_left, mem_compl, hab, Sym2.eq_iff, mem_insert]
    constructor
    · rintro ⟨w, _, h | h⟩
      · exact Or.inl h.1.symm
      · exact Or.inr h.2.symm
    · rintro (rfl | rfl)
      · exact ⟨b, Ne.symm hne, Or.inl ⟨rfl,rfl⟩⟩
      · exact ⟨a, hne, Or.inr ⟨rfl,rfl⟩⟩
  simp_rw [hcross]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_pair hne, two_mul]

omit [DecidableEq E] in
/-- The identity used to pay for all flexibility operations. -/
theorem sum_excess (x : E → ℝ) :
    ∑ v, G.excess x v =
      2 * (∑ e, x e) - 2 * ((Fintype.card V : ℝ) - (Fintype.card F : ℝ)) := by
  have hfree := sum_singletons G.free G.free_loopless (fun _ => (1 : ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one, card_univ] at hfree
  simp only [excess, sum_sub_distrib, sum_add_distrib, hfree,
    sum_singletons G.paid G.paid_loopless x, sum_const, card_univ, nsmul_eq_mul]
  ring

omit [DecidableEq E] in
theorem degree_bound {x : E → ℝ} (n : 2 ≤ Fintype.card V) (hx : G.CutBounds x) :
    (Fintype.card V : ℝ) - (Fintype.card F : ℝ) ≤ ∑ e, x e := by
  have h : 0 ≤ ∑ v, G.excess x v := sum_nonneg fun v _ => G.excess_nonneg n hx v
  rw [G.sum_excess] at h
  linarith

end Network
end MAP
