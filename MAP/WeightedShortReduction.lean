/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.WeightedShortWeak
public import MAP.WeightedDistribution
import MAP.BoundedPrices
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Restricting the terminal networks of a split recursion

A witness records a choice of splits whose terminal networks have no
odd cycle of length at least five in the graph on the weak vertices.
Compression after gluing keeps the support linear in the number of labels.
-/

@[expose] public section
namespace MAP.Weighted

open Finset MAP.Half

inductive ShortLeaves : ∀ {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq E], Network V F E → Prop
  | leaf {V F E : Type} [Fintype V] [Fintype F] [Fintype E] [DecidableEq V] [DecidableEq E]
      {G : Network V F E} (hl : Leaf G) (hg : ShortWeak G) : ShortLeaves G
  | split {V F E : Type} [Fintype V] [Fintype F] [Fintype E] [DecidableEq V] [DecidableEq E]
      {G : Network V F E} {S : Finset V} (h : Split G S)
      (left : ShortLeaves (G.contract (keep S))) (right : ShortLeaves (G.contract (keep Sᶜ))) :
      ShortLeaves G

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq E] {G : Network V F E}

theorem ShortLeaves.reduce (h : ShortLeaves G) (hs : HalfSafe G)
    (base : ∀ (V F E : Type) [Fintype V] [Fintype F] [Fintype E]
      [DecidableEq V] [DecidableEq E] (G : Network V F E), HalfSafe G → Leaf G →
      ShortWeak G → HasLaw G (4 / 5) (Fintype.card E + 1)) :
    HasLaw G (4 / 5) (Fintype.card E + 1) := by
  induction h with
  | leaf hl hg => exact base _ _ _ _ hs hl hg
  | split h _ _ ih ih' =>
    exact (h.combine (ih (hs.contract h.compl.nontrivial.1))
      (ih' (hs.contract h.compl.compl.nontrivial.1))).compress

/-- Convert the four-fifths marginal to the factor 8/5 on the supplied
vector by adding back its unit labels. -/
theorem round_four_fifths (x : E → ℝ) (hh : HalfIntegral x)
    {B : ℕ} (h : HasLaw (normalized G x) (4 / 5) B)
    (c : E → ℝ) (hc : ∀ e, 0 ≤ c e) :
    ∃ Q : Finset E, G.Feasible Q ∧ (∑ e ∈ Q, c e) ≤ 8 / 5 * ∑ e, c e * x e := by
  obtain ⟨I,s,μ,L,_,h⟩ := h
  obtain ⟨i,hi,hb⟩ := BoundedPrices.marginal_bound univ (fun e : ↥(halves x) => c e.val)
    s μ L (α := 4 / 5) h.pos h.total (fun _ _ => subset_univ _) (fun e _ => h.marginal e)
  refine ⟨decoded x (L i),decoded_feasible G x (h.feasible i hi),?_⟩
  have hn : 0 ≤ ∑ e ∈ ones x, c e := sum_nonneg (fun e _ => hc e)
  have he : (∑ e ∈ decoded x (L i), c e) ≤
      (∑ e ∈ ones x, c e) + ∑ e ∈ L i, c e.val := by
    have hu : (∑ e ∈ ones x ∪ (L i).map (incl (halves x)), c e) +
        (∑ e ∈ ones x ∩ (L i).map (incl (halves x)), c e) =
        (∑ e ∈ ones x, c e) + ∑ e ∈ (L i).map (incl (halves x)), c e := sum_union_inter
    have hh : 0 ≤ ∑ e ∈ ones x ∩ (L i).map (incl (halves x)), c e :=
      sum_nonneg (fun e _ => hc e)
    rw [sum_map] at hu
    exact (le_add_of_nonneg_right hh).trans hu.le
  rw [half_cost x hh]
  linarith only [hn,hb,he]

end MAP.Weighted
