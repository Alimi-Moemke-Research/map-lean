/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.CutBasis
public import MAP.JainCount
public import MAP.JainStep
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Jain's factor-two bound for a common integral demand

Restrict the optional graph to the positive support before counting
the rows of a tight laminar basis. A basic boxed solution either buys
nothing or has a coordinate at least one half.
-/

@[expose] public section
namespace MAP.Residual

open Finset MAP.TightRows MAP.BasicPoint Cslib.Multigraph Cslib.WeightedCut

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : Network V F E) (x : E → ℝ)

def supported : Network V F ↥(support x) where
  free := G.free
  paid e := G.paid e.val
  free_loopless := G.free_loopless
  paid_loopless e := G.paid_loopless e.val

omit [Fintype F] in
theorem supported_row (S : Finset V) :
    row (supported G x) S = fun e => row G S e.val := by
  funext e
  simp only [row,mem_edgeCut,supported]

theorem supported_capacity (hx : ∀ e, 0 ≤ x e) (S : Finset V) :
    capacity (supported G x) (fun e => x e.val) S = capacity G x S := by
  rw [capacity,capacity,← row_sum,← row_sum,supported_row]
  congr 1
  let v (e : E) := row G S e * x e
  change (∑ e : ↥(support x), v e.val) = ∑ e, v e
  rw [← sum_subtype (support x) (fun _ => Iff.rfl) v]
  apply sum_subset (subset_univ _)
  intro e _ he
  have hz : x e = 0 := le_antisymm (le_of_not_gt (mt mem_support.mpr he)) (hx e)
  simp [v,hz]

theorem supported_heavy (hx : ∀ e, 0 ≤ x e) {k : ℕ} {r : V}
    (hb : HasBasis G x k r (fractional x)) :
    (∀ e, x e = 0) ∨ ∃ e, 1 / 2 ≤ x e := by
  by_cases hh : ∃ e, 1 / 2 ≤ x e
  · exact .inr hh
  push Not at hh
  obtain ⟨L,hL,hl,hi,hcard⟩ := hb.of_fractional (fun e => by linarith [hh e])
  left
  intro e
  by_contra hn
  have hp : Nonempty ↥(support x) := ⟨⟨e,mem_support.mpr (lt_of_le_of_ne (hx e) (Ne.symm hn))⟩⟩
  have ht : ∀ S ∈ L, Tight (supported G x) (fun e => x e.val) k S := by
    intro S hS
    have old := ((mem_oriented G x k).mp (hL hS)).1
    exact ⟨old.1,(supported_capacity G x hx S).trans old.2⟩
  have hi' : LinearIndepOn ℝ (row (supported G x)) (↑L : Set (Finset V)) := by
    have hr : row (supported G x) = fun S e => row G S e.val := funext (supported_row G x)
    rw [hr]
    exact hi
  have hlt := jain_count (fun e => ⟨mem_support.mp e.property,hh e.val⟩) hl ht hi' hp
  rw [Fintype.card_coe,hcard] at hlt
  exact lt_irrefl _ hlt

theorem heavy_point (k : ℕ) : HeavyPoint k := by
  intro V F E _ _ _ _ _ _ G x c hx hs hc
  by_cases hv : Nonempty V
  · obtain ⟨r⟩ := hv
    obtain ⟨y,hy,hcut,hcost,hb⟩ :=
      exists_basis_box G k r c x (fun e => (hc e).le) hx hs
    exact ⟨y,hy,hcut,hcost,supported_heavy G y (fun e => (hy e).1) hb⟩
  refine ⟨x,hx,hs,le_rfl,.inl ?_⟩
  intro e
  obtain ⟨p,_⟩ := Sym2.mk_surjective (G.paid e)
  exact (hv ⟨p.1⟩).elim

/-- The factor-two existence theorem for arbitrary natural demand. -/
theorem jain (k : ℕ) : Jain k := (heavy_point k).round

end MAP.Residual
