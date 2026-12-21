/- SPDX-License-Identifier: Apache-2.0 -/
module

public import SparseDesignated
public import SparseCover
public import MAP.SparseHit
import Mathlib.Algebra.Order.Field.Basic

/-!
# Purchasing the medium labels that hit the designated cuts

The executable cover works on shores oriented away from the first
vertex. A shore and its complement have the same boundary. The marks
selected by the algorithm satisfy the disjointness condition in the
charge estimate.
-/

@[expose] public section
namespace MAP.Backend.Thin

open Finset Turing.MultiTapeTM

variable (I : Input) (p : Face.Point) (q : ℕ) (A : List ℕ)

def hit : List ℕ := cover I (mid I p q) (designated I p q A)

@[fun_prop] theorem hit_polytime :
    ComputableInPolyTime (fun x : ((Input × Face.Point) × ℕ) × List ℕ =>
      hit x.1.1.1 x.1.1.2 x.1.2 x.2)
      (encProd encThreshold encNames) encNames := by
  have hp := ComputableInPolyTime.fst encThreshold encNames
  have hm := mid_polytime.comp hp
  have hc := cover_polytime.comp ((hp.fst'.fst'.prod hm).prod designated_polytime)
  exact hc

variable (h : Valid I) (hi : (network I h).IsInstance)
    (hp : p.1.length = I.2.2.length) (hd : 0 < p.2)
    (hx : (network I h).LPFeasible (Face.decode I h p)) (hq : 4 ≤ q)

local notation "G" => network I h
local notation "x" => Face.decode I h p
local notation "t" => (1 / (q : ℝ))

include hi hp hd hx hq

theorem hit_spec (h3 : Sparse.AtThree G x t (selection I.2.2 A)) :
    let Z := selection I.2.2 (hit I p q A)
    Z ⊆ Sparse.medium x t ∧
    (∀ S, Sparse.Designated G x t (selection I.2.2 A) S →
      (Sparse.boundary G x t S ∩ Z).Nonempty) ∧
    (Z.card : ℝ) ≤ (Sparse.m G : ℝ) / 3 +
      2 * ((Sparse.P G x : ℝ) + Sparse.N G x t) + 2 * Sparse.excess G x / t := by
  dsimp only [hit]
  let r := root I (vertices_ne_nil I h hi)
  have hl := h3.laminar r
  have he : coverBoundary I h (mid I p q) = Sparse.boundary G x t := by
    funext S
    rw [coverBoundary,mid_spec I p q h hp hd hx hq,Sparse.boundary]
  have H := cover_spec I h (mid I p q) (designated I p q A)
  rw [designated_spec I p q A h hi hp hd hx hq h3,he] at H
  have hb (S) (hs : S ∈ Sparse.shores G x t (selection I.2.2 A) r) :
      (Sparse.boundary G x t S).Nonempty := by
    rw [← card_pos,(Sparse.mem_shores.mp hs).1.2.2.1]
    decide
  obtain ⟨D,hD,hcard,hcover,hmem,hsep⟩ :=
    H hl (fun _ hs => (Sparse.mem_shores.mp hs).1.1.1) hb
      (fun _ _ _ _ _ _ => Sparse.boundary_interval)
  refine ⟨?_,?_,?_⟩
  · intro e he'
    obtain ⟨S,_,hS⟩ := hmem e he'
    exact (mem_inter.mp hS).2
  · intro S hs
    rw [inter_comm]
    by_cases hr : r ∈ S
    · rw [← Sparse.boundary_compl (S := S)]
      exact hcover Sᶜ (Sparse.mem_shores.mpr ⟨hs.compl,fun h => mem_compl.mp h hr⟩)
    · exact hcover S (Sparse.mem_shores.mpr ⟨hs,hr⟩)
  · have hq' : (4 : ℝ) ≤ q := by exact_mod_cast hq
    have ht : 0 < t := one_div_pos.mpr (lt_of_lt_of_le (by norm_num) hq')
    have ht' : t ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hq'
    exact (Nat.cast_le.mpr hcard).trans (Sparse.marked_bound hi hx ht ht' (hl.mono hD)
      (fun _ hs => (Sparse.mem_shores.mp (hD hs)).1) hsep)

end MAP.Backend.Thin
