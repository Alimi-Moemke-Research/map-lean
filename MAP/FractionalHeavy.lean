/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.CutBasisCore
public import MAP.JainCount
import MAP.Bridgeless
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A heavy coordinate among the fractional labels

A cut has the same capacity after we make the unit labels mandatory
and discard the zero labels. The resulting network has precisely the
columns on which the given laminar family is independent.
-/

@[expose] public section
namespace MAP.Residual

open Finset MAP.TightRows MAP.BasicPoint Cslib.Multigraph

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : Network V F E) (x : E → ℝ)

private noncomputable def unitLabels : Finset E := univ.filter (fun e => x e = 1)

private noncomputable def fractionalNetwork : Network V (F ⊕ ↥(unitLabels x)) ↥(fractional x) where
  free := G.solutionEnds (unitLabels x)
  paid e := G.paid e.val
  free_loopless
    | .inl f => G.free_loopless f
    | .inr e => G.paid_loopless e.val
  paid_loopless e := G.paid_loopless e.val

omit [Fintype F] in
private theorem fractional_row (S : Finset V) :
    row (fractionalNetwork G x) S = fun e => row G S e.val := by
  funext e
  simp only [row,mem_edgeCut,fractionalNetwork]

private theorem fractional_capacity (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1) (S : Finset V) :
    capacity (fractionalNetwork G x) (fun e => x e.val) S = capacity G x S := by
  let T := edgeCut G.paid S
  have hunit : ∑ e ∈ T ∩ unitLabels x, x e = ((T ∩ unitLabels x).card : ℝ) := by
    calc
      _ = ∑ _e ∈ T ∩ unitLabels x, (1 : ℝ) :=
        sum_congr rfl fun _ he => (mem_filter.mp (mem_inter.mp he).2).2
      _ = _ := by simp
  have hfrac : ∑ e ∈ T ∩ fractional x, x e = ∑ e ∈ T \ unitLabels x, x e := by
    apply sum_subset
    · intro e he
      obtain ⟨hT,hf⟩ := mem_inter.mp he
      exact mem_sdiff.mpr ⟨hT,fun h => (mem_fractional.mp hf).2.ne (mem_filter.mp h).2⟩
    · intro e he hf
      obtain ⟨hT,hu⟩ := mem_sdiff.mp he
      have hlt : x e < 1 := lt_of_le_of_ne (hx e).2
        (fun h => hu (mem_filter.mpr ⟨mem_univ _,h⟩))
      exact le_antisymm (le_of_not_gt fun hp =>
        hf (mem_inter.mpr ⟨hT,mem_fractional.mpr ⟨hp,hlt⟩⟩)) (hx e).1
  rw [capacity_eq, fractional_row, capacity]
  rw [← sum_subtype (fractional x) (fun _ => Iff.rfl) (fun e => row G S e * x e)]
  simp only [row,ite_mul,one_mul,zero_mul,← sum_filter,filter_mem_eq_inter]
  change ((edgeCut (G.solutionEnds (unitLabels x)) S).card : ℝ) +
    ∑ e ∈ fractional x ∩ T, x e = ((edgeCut G.free S).card : ℝ) + ∑ e ∈ T, x e
  rw [G.solutionEnds_cut,Nat.cast_add,add_assoc,inter_comm (fractional x),hfrac,
    ← hunit,sum_inter_add_sum_sdiff]

/-- Every nonintegral boxed solution with a tight laminar basis on the
fractional coordinates has a fractional coordinate at least one half. -/
theorem fractional_heavy (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1) {k : ℕ} {r : V}
    (hb : HasBasis G x k r (fractional x)) :
    (∀ e, x e = 0 ∨ x e = 1) ∨ ∃ e, 1 / 2 ≤ x e ∧ x e < 1 := by
  by_cases hh : ∃ e, 1 / 2 ≤ x e ∧ x e < 1
  · exact .inr hh
  left
  intro a
  by_contra ha
  have hp : Nonempty ↥(fractional x) := ⟨⟨a,mem_fractional.mpr
    ⟨lt_of_le_of_ne (hx a).1 (fun h => ha (.inl h.symm)),
      lt_of_le_of_ne (hx a).2 (fun h => ha (.inr h))⟩⟩⟩
  obtain ⟨L,hL,hl,hi,hcard⟩ := hb
  have ht : ∀ S ∈ L, Tight (fractionalNetwork G x) (fun e => x e.val) k S := by
    intro S hS
    have old := ((mem_oriented G x k).mp (hL hS)).1
    exact ⟨old.1,(fractional_capacity G x hx S).trans old.2⟩
  have hi' : LinearIndepOn ℝ (row (fractionalNetwork G x)) (↑L : Set (Finset V)) := by
    rw [show row (fractionalNetwork G x) = fun S e => row G S e.val from
      funext (fractional_row G x)]
    exact hi
  have hsmall : ∀ e : ↥(fractional x), 0 < x e.val ∧ x e.val < 1 / 2 := by
    intro e
    obtain ⟨h₀,h₁⟩ := mem_fractional.mp e.property
    exact ⟨h₀,lt_of_not_ge fun h => hh ⟨e.val,h,h₁⟩⟩
  have hlt := jain_count hsmall hl ht hi' hp
  rw [Fintype.card_coe,hcard] at hlt
  exact lt_irrefl _ hlt

end MAP.Residual
