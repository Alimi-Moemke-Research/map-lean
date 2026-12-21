/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Spec
public import MAP.BasicPoint
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Odd-cut inequalities and labelled T-joins

A label whose ends coincide does not cross a cut. Thus contraction
can keep all original labels, including any that become loops.
-/

@[expose] public section
noncomputable section
namespace MAP.Join

open Finset Cslib.Multigraph

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : E → Sym2 V) (T : Finset V) (x : E → ℝ)

/-- The odd-cut inequalities. Nonnegativity is stated separately. -/
def Safe : Prop :=
  ∀ S : Finset V, (S ∩ T).card % 2 = 1 → 1 ≤ ∑ e ∈ edgeCut G S, x e

/-- The selected labels have precisely T as their odd-degree vertices. -/
def IsJoin (J : Finset E) : Prop :=
  ∀ v, (edgeCut G {v} ∩ J).card % 2 = if v ∈ T then 1 else 0

/-- A nontrivial tight odd cut with at least two vertices on each side. -/
structure Split (S : Finset V) : Prop where
  odd : (S ∩ T).card % 2 = 1
  tight : ∑ e ∈ edgeCut G S, x e = 1
  left : 2 ≤ S.card
  right : 2 ≤ Sᶜ.card

def row (S : Finset V) (e : E) : ℝ := if e ∈ edgeCut G S then 1 else 0

def rhs (S : Finset V) : ℝ := if (S ∩ T).card % 2 = 1 then 1 else -1

theorem row_sum (S : Finset V) :
    (∑ e, row G S e * x e) = ∑ e ∈ edgeCut G S, x e := by
  simp only [row,ite_mul,one_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter]

theorem safe_iff (hx : ∀ e, 0 ≤ x e) :
    Safe G T x ↔ ∀ S, rhs T S ≤ ∑ e, row G S e * x e := by
  simp only [row_sum]
  constructor
  · intro hs S
    unfold rhs
    split
    next h => exact hs S h
    next => exact (neg_nonpos.mpr zero_le_one).trans (sum_nonneg fun e _ => hx e)
  intro h S hS
  simpa only [rhs,ite_eq_left hS] using h S

/-- A hitting set crosses every odd cut at least once. -/
def Hit (J : Finset E) : Prop :=
  ∀ S : Finset V, (S ∩ T).card % 2 = 1 → (edgeCut G S ∩ J).Nonempty

/-- A finite law of hitting sets with the prescribed marginals. -/
structure Law {I : Type} (s : Finset I) (μ : I → ℝ) (L : I → Finset E) : Prop where
  pos : ∀ i ∈ s, 0 < μ i
  total : ∑ i ∈ s, μ i = 1
  feasible : ∀ i ∈ s, Hit G T (L i)
  marginal : ∀ e, (∑ i ∈ s, if e ∈ L i then μ i else 0) = x e

def HasLaw : Prop :=
  ∃ (I : Type) (s : Finset I) (μ : I → ℝ) (L : I → Finset E), Law G T x s μ L

end MAP.Join
