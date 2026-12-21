/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.PerfectSplit
import MAP.EvenCuts
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Size of the perfect matching reduction

Each paid label contributes the product of the numbers of realizations
still available at its two ends. A split preserves the sum of these
products, which bounds the number of labels throughout the construction.
-/

@[expose] public section
namespace MAP.PerfectSplit
open Finset Cslib.Multigraph MAP.EvenCuts

variable {V F E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype F] (G : Network V F E) (v : V)

def copies (u : V) : ℕ := if (incidence G.free u).card = 0 then 2 else 1

def ways : Sym2 V → ℕ :=
  Sym2.lift ⟨fun a b => copies G a * copies G b,fun _ _ => Nat.mul_comm _ _⟩

def potential := ∑ e, ways G (G.paid e)

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem ways_mk (a b : V) :
    ways G s(a,b) = copies G a * copies G b := rfl

omit [Fintype V] [DecidableEq E] in
theorem potential_bounds : Fintype.card E ≤ potential G ∧ potential G ≤ 4 * Fintype.card E := by
  have he (e) : 1 ≤ ways G (G.paid e) ∧ ways G (G.paid e) ≤ 4 := by
    obtain ⟨a,b,h⟩ : ∃ a b, G.paid e = s(a,b) := by
      obtain ⟨a,b⟩ := G.paid e
      exact ⟨a,b,rfl⟩
    rw [h,ways_mk]
    unfold copies
    split_ifs <;> decide
  constructor
  · have h := sum_le_sum (s := univ) (fun e _ => (he e).1)
    simpa [potential] using h
  · have h := sum_le_sum (s := univ) (fun e _ => (he e).2)
    simpa [potential,Nat.mul_comm] using h

omit [DecidableEq E] in
private theorem copies_some (u : V) :
    copies (split G v) (some u) = if u = v then 1 else copies G u := by
  by_cases hu : u = v
  · simp [copies,hu,incidence_split]
  · unfold copies
    rw [incidence_other G v u hu,card_map,ite_eq_right hu]

omit [DecidableEq E] in
private theorem copies_reroute (u : V) :
    copies (split G v) (reroute v u) = copies (split G v) (some u) := by
  by_cases hu : u = v
  · simp [reroute,hu,copies,incidence_split,incidence_none]
  · simp [reroute,hu]

omit [DecidableEq E] in
theorem split_potential (hv : (incidence G.free v).card = 0) :
    potential (split G v) = potential G := by
  classical
  let f (e : E) := ways (split G v) (Sym2.map (reroute v) (G.paid e))
  have hs : (∑ i : Extra G v, ways (split G v) ((split G v).paid (.inr i))) =
      ∑ e ∈ edgeCut G.paid {v}, f e :=
    (sum_subtype (edgeCut G.paid {v}) (p := fun e => e ∈ edgeCut G.paid {v})
      (fun _ => Iff.rfl) f).symm
  unfold potential
  rw [Fintype.sum_sum_type,hs,← univ_inter (edgeCut G.paid {v}),← filter_mem_eq_inter,
    sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  obtain ⟨a,b,h⟩ : ∃ a b, G.paid e = s(a,b) := by
    obtain ⟨a,b⟩ := G.paid e
    exact ⟨a,b,rfl⟩
  have hne : a ≠ b := by simpa [h,Sym2.mk_isDiag_iff] using G.paid_loopless e
  change ways (split G v) (Sym2.map some (G.paid e)) +
    (if e ∈ edgeCut G.paid {v} then f e else 0) = _
  simp only [mem_cut_of_eq h,mem_singleton,f,h,Sym2.map_mk,ways_mk,
    copies_reroute,copies_some]
  have hv' : copies G v = 2 := by simp [copies,hv]
  by_cases ha : a = v
  · subst a
    simp [hne.symm,hv',two_mul]
  by_cases hb : b = v
  · subst b
    simp [ha,hv',mul_two]
  simp [ha,hb]

end MAP.PerfectSplit
