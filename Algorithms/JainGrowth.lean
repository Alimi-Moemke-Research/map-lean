/- SPDX-License-Identifier: Apache-2.0 -/
module

public import JainLoop
public import FaceGrowth
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import Mathlib.Data.Nat.Size
import Mathlib.Logic.Function.Iterate

/-!
# Bit growth during iterative rounding

The face walk increases the bit length of the common denominator by at most
a polynomial in the fixed dimension. Rounding then bounds every numerator by
that denominator. This estimate holds on arbitrary input points and jobs.
-/

@[expose] public section
namespace MAP.Backend.Face

open Turing.MultiTapeTM

private theorem up_abs_le (b : ℕ) (z : ℤ) : (up b z).natAbs ≤ b := by
  unfold up
  split_ifs <;> omega

private theorem roundStep_entry (j : Job) (p : Point) {z : ℤ}
    (hz : z ∈ (roundStep j p).1) : z.natAbs ≤ (roundStep j p).2 := by
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hz
  exact up_abs_le _ y

/-- Rounding preserves the dimension, and each face walk incurs an additive
cost in the bit length of the denominator. -/
theorem rounds_growth (j : Job) (p : Point) (i : ℕ) :
    let n := p.1.length
    let q := (roundStep j)^[i] p
    q.1.length = n ∧
      (encNat q.2).length ≤ (encNat p.2).length + i * (n * kernelBound n) := by
  induction i with
  | zero => simp
  | succ i ih =>
    obtain ⟨hn,hb⟩ := ih
    let q := (roundStep j)^[i] p
    have hw : (pinned j q).1.length = q.1.length :=
      (walk_growth (freeze (j.1,q)) (limit (j.1,true)) j.2 q q.1.length le_rfl).1
    have hd := run_denominator (freeze (j.1,q)) (limit (j.1,true)) j.2 q
    change q.1.length = p.1.length at hn
    rw [hn] at hd
    dsimp only
    rw [Function.iterate_succ_apply']
    constructor
    · change ((pinned j q).1.map _).length = _
      rw [List.length_map,hw,hn]
    · rw [Nat.succ_mul,← Nat.add_assoc]
      exact hd.trans (Nat.add_le_add_right hb _)

private theorem clipped_length {q : Point} {m bits : ℕ} (hn : q.1.length ≤ m)
    (hd : (encNat q.2).length ≤ bits) (hz : ∀ z ∈ q.1, z.natAbs ≤ q.2) :
    (encPoint q).length ≤ 2 * (m * (2 * (bits + 1) + 1)) + 1 + bits := by
  have hv : (encVec q.1).length ≤ m * (2 * (bits + 1) + 1) := by
    refine (length_encList_le encIntBin q.1 (b := bits + 1) ?_).trans (Nat.mul_le_mul_right _ hn)
    intro z h
    rw [length_encIntBin]
    rw [length_encNat_eq_size] at hd
    exact Nat.succ_le_succ ((Nat.size_le_size (hz z h)).trans hd)
  simp only [encPoint,length_encProd]
  omega

private def roundSize (c d m : ℕ) : ℕ :=
  let bits := m + m * (m * (c * (m + 1) ^ d))
  2 * (m * (2 * (bits + 1) + 1)) + 1 + bits

/-- A single polynomial in the initial point size bounds every intermediate
encoding during iterative rounding, uniformly in the job. -/
theorem integral_bounded :
    ∃ f : ℕ → ℕ, Cslib.PolynomiallyBounded f ∧
      ∀ (j : Job) (p : Point) (i : ℕ), i ≤ p.1.length →
        (encPoint ((roundStep j)^[i] p)).length ≤ f (encPoint p).length := by
  obtain ⟨c,d,hc⟩ := (PolyBounded.of_polynomiallyBounded id kernelBound_poly).exists_le
  refine ⟨roundSize c d,by unfold roundSize; dsimp only; fun_prop,?_⟩
  intro j p i hi
  cases i with
  | zero => exact (Nat.le_add_right _ _).trans (Nat.le_add_left _ _)
  | succ i =>
    let m := (encPoint p).length
    have hnm : p.1.length ≤ m := (length_le_length_encList encIntBin p.1).trans
      (length_le_encProd_left encVec encNat p)
    have hk : kernelBound p.1.length ≤ c * (m + 1) ^ d :=
      (hc p.1.length).trans (Nat.mul_le_mul_left c
        (Nat.pow_le_pow_left (Nat.add_le_add_right hnm 1) d))
    obtain ⟨hn,hd⟩ := rounds_growth j p (i + 1)
    have hb := hd.trans (Nat.add_le_add (length_le_encProd_right encVec encNat p)
      (Nat.mul_le_mul (hi.trans hnm) (Nat.mul_le_mul hnm hk)))
    refine clipped_length (hn.le.trans hnm) hb ?_
    rw [Function.iterate_succ_apply']
    exact fun _ hz => roundStep_entry _ _ hz

end MAP.Backend.Face
