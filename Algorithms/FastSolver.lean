/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ReverseDelete
public import StrictSolver
public import PotentialBackend
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Certifying a short reverse-deletion solution

The number of blocks is an integral lower bound on every feasible LP
value. It certifies the strict guarantee whenever the pruned solution
passes the length test. Otherwise the strict solver supplies the output.
-/

@[expose] public section
namespace MAP.Backend

open Finset Cslib.Complexity Turing.MultiTapeTM

def fastAccept (length blocks : ℕ) : Bool := decide (2 * length + 1 ≤ 3 * blocks)

def solveFast (I : Input) : List ℕ :=
  let xs := prune I
  if fastAccept xs.length (inactiveCount (blockGraph I) []) then xs else solveStrict I

private theorem fastAccept_polytime :
    ComputableInPolyTime (fun x : ℕ × ℕ => fastAccept x.1 x.2)
      (encProd encUnary encUnary) encBool := by
  unfold fastAccept
  fun_prop

theorem solveFast_polytime : ComputableInPolyTime solveFast encInput encNames := by
  have n := (ComputableInPolyTime.length encNat (encL := encNames)).comp prune_polytime
  have m := inactiveCount_polytime.comp (blockGraph_polytime.prod (ComputableInPolyTime.const []))
  exact ComputableInPolyTime.ite (fastAccept_polytime.comp (n.prod m))
    prune_polytime solveStrict_polytime

private theorem block_floor (I : Input) (h : Valid I) (hi : (network I h).IsInstance)
    (x : Entry I.2.2 → ℝ) (hx : (network I h).LPFeasible x) :
    inactiveCount (blockGraph I) [] ≤ ⌊∑ e, x e⌋₊ := by
  rw [inactiveCount_blocks I [] h hi.2.1]
  apply (Nat.sub_le _ _).trans
  apply Nat.le_floor
  have hc : (Fintype.card (network I h).Block : ℝ) + Fintype.card (Entry I.2.1) =
      Fintype.card (Vtx I) := by exact_mod_cast (network I h).card_block_add_free hi.2.1
  have hv := (network I h).degree_bound hi.1 hx.2
  rwa [← hc,add_sub_cancel_right] at hv

/-- The fast branch and the fallback both satisfy Corollary A.1. -/
theorem fast_polytime :
    ComputableInPolyTime solveFast encInput encNames ∧
    ∀ (I : Input) (h : Valid I), (network I h).IsInstance →
      (solveFast I).Nodup ∧ (∀ k ∈ solveFast I, k ∈ I.2.2.map Prod.fst) ∧
      (network I h).Feasible (selection I.2.2 (solveFast I)) ∧
      ∀ x : Entry I.2.2 → ℝ, (network I h).LPFeasible x →
        (solveFast I).length ≤ (3 * ⌊∑ e, x e⌋₊ - 1) / 2 := by
  refine ⟨solveFast_polytime,?_⟩
  intro I h hi
  unfold solveFast
  dsimp only
  split
  next ok =>
    obtain ⟨hn,hk,hf⟩ := prune_spec I h hi
    refine ⟨hn,hk,hf,?_⟩
    intro x hx
    have := block_floor I h hi x hx
    rw [fastAccept,decide_eq_true_eq] at ok
    omega
  exact strict_polytime.2 I h hi

end MAP.Backend
