/- SPDX-License-Identifier: Apache-2.0 -/
module

public import HalfState
public import MAP.Near
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

/-!
# Appendix C. Recovering a half-integral vector from the residual purchases

Each paid key has two, one, or zero reserved copies. A residual purchase adds
one more copy. Reading the table in order, keep keys with total multiplicity
two in the first list and keys with total multiplicity one in the second.
-/

@[expose] public section
namespace MAP.Backend.Face

open Finset Cslib.Multigraph Cslib.Complexity Turing.MultiTapeTM

def copyCount (O H P : List ℕ) (i : ℕ) : ℕ :=
  (if i ∈ O then 2 else 0) + (if i ∈ H then 1 else 0) + (if i ∈ P then 1 else 0)

def halfKeys (t : Table) (O H P : List ℕ) : HalfState :=
  ((t.map Prod.fst).filter fun i => decide (copyCount O H P i = 2),
   (t.map Prod.fst).filter fun i => decide (copyCount O H P i = 1))

@[fun_prop] theorem halfKeys_polytime :
    ComputableInPolyTime (fun z : (Table × HalfState) × List ℕ =>
      halfKeys z.1.1 z.1.2.1 z.1.2.2 z.2)
      (encProd (encProd encTable encHalfState) encNames) encHalfState := by
  unfold halfKeys copyCount
  fun_prop

variable (I : Input) (O H P : List ℕ) (x : Entry I.2.2 → ℝ)
  (hr : ∀ e, Near.reserve (x e) = (if e ∈ selection I.2.2 O then 2 else 0) +
    (if e ∈ selection I.2.2 H then 1 else 0))

include hr in
private theorem copyCount_point (e : Entry I.2.2) :
    Near.point x (selection I.2.2 P) e = (copyCount O H P e.val.1 : ℝ) / 2 := by
  simp only [Near.point,hr,mem_selection,copyCount,Nat.cast_add,Nat.cast_ite,
    Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]

theorem reserved_sum (I : Input) (h : Backend.Valid I) (O H : List ℕ) (x : Entry I.2.2 → ℝ)
    (hr : ∀ e, Near.reserve (x e) = (if e ∈ selection I.2.2 O then 2 else 0) +
      (if e ∈ selection I.2.2 H then 1 else 0)) (S : Finset (Vtx I)) :
    (∑ e ∈ edgeCut (network I h).paid S, Near.reserve (x e)) =
      2 * (edgeCut (network I h).paid S ∩ selection I.2.2 O).card +
      (edgeCut (network I h).paid S ∩ selection I.2.2 H).card := by
  simp only [hr,sum_add_distrib,← sum_filter,filter_mem_eq_inter,sum_const,
    smul_eq_mul,mul_one,mul_comm _ (2 : ℕ)]


theorem halfKeys_spec (I : Input) (_h : Backend.Valid I) (O H P : List ℕ)
    (x : Entry I.2.2 → ℝ)
    (hr : ∀ e, Near.reserve (x e) = (if e ∈ selection I.2.2 O then 2 else 0) +
      (if e ∈ selection I.2.2 H then 1 else 0)) :
    let q := halfKeys I.2.2 O H P
    let y := Near.point x (selection I.2.2 P)
    selection I.2.2 q.1 = Half.ones y ∧ selection I.2.2 q.2 = Half.halves y := by
  dsimp only
  constructor
  · ext e
    rw [Half.mem_ones,copyCount_point I O H P x hr e,div_eq_iff (by norm_num : (2 : ℝ) ≠ 0),
      one_mul]
    simp [halfKeys,key_mem e]
    norm_cast
  · ext e
    rw [Half.mem_halves,copyCount_point I O H P x hr e,
      div_left_inj₀ (by norm_num : (2 : ℝ) ≠ 0)]
    simp [halfKeys,key_mem e]

end MAP.Backend.Face
