/- SPDX-License-Identifier: Apache-2.0 -/
module

public import KernelCore
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.PolyTime

/-!
# Time and output bounds for an integral kernel direction

The column count has a unary encoding and all entries use signed binary.
For an input of at most n rows of at most n entries from {-1, 0, 1},
the full encoded input has quadratic length. Polynomial running time
therefore bounds the output length by a polynomial in n alone.
-/

@[expose] public section
namespace MAP.Backend.Face

open Cslib.LinearAlgebra Turing.MultiTapeTM

@[fun_prop] theorem kernelTable_polytime :
    ComputableInPolyTime (fun x : ℕ × List (List ℤ) => kernelTable x.1 x.2)
      (encProd encUnary (encList (encList encIntBin))) RatTable.enc := by
  have h : ComputableInPolyTime (fun x : ℕ × List (List ℤ) =>
      (x.2.length,x.1,x.2.map (List.map fun t : ℤ => (t : ℚ))))
      (encProd encUnary (encList (encList encIntBin)))
      (encProd encUnary (encProd encUnary (encList (encList encRat)))) := by
    fun_prop
  exact h.of_enc_eq fun _ => rfl

@[fun_prop] theorem kernelVec_polytime :
    ComputableInPolyTime (fun x : ℕ × List (List ℤ) => kernelVec x.1 x.2)
      (encProd encUnary (encList (encList encIntBin))) (encList encIntBin) := by
  unfold kernelVec
  fun_prop

variable {n : ℕ} {rs : List (List ℤ)}

/-- In signed binary, each allowed entry occupies at most two bits.
The list and product framing are included in this bound. -/
theorem kernel_input_length_le (hr : rs.length ≤ n) (hw : ∀ r ∈ rs, r.length ≤ n)
    (he : ∀ r ∈ rs, ∀ z ∈ r, z = -1 ∨ z = 0 ∨ z = 1) :
    (encProd encUnary (encList (encList encIntBin)) (n,rs)).length ≤
      2 * n + 1 + n * (2 * (n * 5) + 1) := by
  simp only [length_encProd,encUnary_apply,List.length_replicate]
  refine Nat.add_le_add_left ((length_encList_le (encList encIntBin) rs (b := n * 5) ?_).trans
    (Nat.mul_le_mul_right _ hr)) _
  intro r h
  refine (length_encList_le encIntBin r (b := 2) ?_).trans (Nat.mul_le_mul_right _ (hw r h))
  intro z hz
  rw [length_encIntBin]
  rcases he r h z hz with rfl|rfl|rfl <;> decide

theorem kernelVec_bound_exists :
    ∃ B : ℕ → ℕ, Cslib.PolynomiallyBounded B ∧ ∀ (n : ℕ) (rs : List (List ℤ)),
      rs.length ≤ n → (∀ r ∈ rs, r.length ≤ n) →
      (∀ r ∈ rs, ∀ z ∈ r, z = -1 ∨ z = 0 ∨ z = 1) →
      (encList encIntBin (kernelVec n rs)).length ≤ B n := by
  obtain ⟨c,d,h⟩ := kernelVec_polytime.polyBounded_length.exists_le
  refine ⟨fun m => c * (2 * m + 1 + m * (2 * (m * 5) + 1) + 1) ^ d,by fun_prop,?_⟩
  intro m rows hr hw he
  exact (h (m,rows)).trans (Nat.mul_le_mul_left c
    (Nat.pow_le_pow_left (Nat.add_le_add_right (kernel_input_length_le hr hw he) 1) d))

/-- A common bound depending only on the number of columns. -/
noncomputable def kernelBound : ℕ → ℕ := Classical.choose kernelVec_bound_exists

@[fun_prop] theorem kernelBound_poly : Cslib.PolynomiallyBounded kernelBound :=
  (Classical.choose_spec kernelVec_bound_exists).1

theorem kernelVec_length_le (hr : rs.length ≤ n) (hw : ∀ r ∈ rs, r.length ≤ n)
    (he : ∀ r ∈ rs, ∀ z ∈ r, z = -1 ∨ z = 0 ∨ z = 1) :
    (encList encIntBin (kernelVec n rs)).length ≤ kernelBound n :=
  (Classical.choose_spec kernelVec_bound_exists).2 n rs hr hw he

theorem kernelVec_entry_le (hr : rs.length ≤ n) (hw : ∀ r ∈ rs, r.length ≤ n)
    (he : ∀ r ∈ rs, ∀ z ∈ r, z = -1 ∨ z = 0 ∨ z = 1) {z : ℤ} (hz : z ∈ kernelVec n rs) :
    (encIntBin z).length ≤ kernelBound n :=
  (length_le_encList_of_mem _ hz).trans (kernelVec_length_le hr hw he)

/-- The same estimate as a bound on the magnitude of each coordinate. -/
theorem kernelVec_abs_lt (hr : rs.length ≤ n) (hw : ∀ r ∈ rs, r.length ≤ n)
    (he : ∀ r ∈ rs, ∀ z ∈ r, z = -1 ∨ z = 0 ∨ z = 1) {z : ℤ} (hz : z ∈ kernelVec n rs) :
    z.natAbs < 2 ^ kernelBound n := by
  have h := kernelVec_entry_le hr hw he hz
  rw [length_encIntBin] at h
  exact Nat.size_le.mp (Nat.le_of_succ_le h)

end MAP.Backend.Face
