/- SPDX-License-Identifier: Apache-2.0 -/
module

public import RootSolver
public import CycleSolver
public import SelectSolution

/-!
# Corollary A.1. Strict matching augmentation

Try each root and each possible first link. Feasibility testing and
minimization depend only on the graph. The comparison vector determines
which of the computed candidates certifies the bound.
-/

@[expose] public section
namespace MAP.Backend

open Finset Cslib.Complexity Turing.MultiTapeTM

set_option synthInstance.maxSize 1024

def strictCandidates (I : Input) : List (List ℕ) := rootSolutions I ++ cycleSolutions I

def solveStrict (I : Input) : List ℕ := bestSolution I (strictCandidates I)

set_option maxHeartbeats 1300000 in
theorem solveStrict_polytime :
    ComputableInPolyTime solveStrict encInput encNames := by
  have p : ComputableInPolyTime strictCandidates encInput (encList encNames) :=
    (ComputableInPolyTime.listAppend encNames).comp (g := fun I => (rootSolutions I,cycleSolutions I))
      (rootSolutions_polytime.prod cycleSolutions_polytime)
  exact bestSolution_polytime.comp (g := fun I => (I,strictCandidates I))
    (ComputableInPolyTime.id'.prod p)

theorem strictCandidates_spec (I : Input) (h : Valid I) (hi : (network I h).IsInstance)
    (x : Entry I.2.2 → ℝ) (hx : (network I h).LPFeasible x) :
    ∃ y ∈ strictCandidates I, (network I h).Feasible (selection I.2.2 y) ∧
      2 * (selection I.2.2 y).card + 1 ≤ 3 * ⌊∑ e, x e⌋₊ := by
  obtain ⟨y,hy,hf,hb | ⟨hall,hev,hs⟩⟩ := rootSolutions_spec I h hi x hx
  · exact ⟨y,List.mem_append_left _ hy,hf,hb⟩
  obtain ⟨z,hz,hfz,hc⟩ := cycleSolutions_spec I h hi x hx hall hev hs
  have hd : Fintype.card (network I h).Block ≤ ⌊∑ e, x e⌋₊ := by
    apply Nat.le_floor
    have hc' : (Fintype.card (network I h).Block : ℝ) + Fintype.card (Entry I.2.1) =
        Fintype.card (Vtx I) := by exact_mod_cast (network I h).card_block_add_free hi.2.1
    have hv := (network I h).degree_bound hi.1 hx.2
    rwa [← hc',add_sub_cancel_right] at hv
  exact ⟨z,List.mem_append_right _ hz,hfz,by omega⟩

/-- The output is independent of the comparison vector, including
the choice between a restart and an alternating first cycle. -/
theorem strict_polytime :
    ComputableInPolyTime solveStrict encInput encNames ∧
    ∀ (I : Input) (h : Valid I), (network I h).IsInstance →
      (solveStrict I).Nodup ∧ (∀ k ∈ solveStrict I, k ∈ I.2.2.map Prod.fst) ∧
      (network I h).Feasible (selection I.2.2 (solveStrict I)) ∧
      ∀ x : Entry I.2.2 → ℝ, (network I h).LPFeasible x →
        (solveStrict I).length ≤ (3 * ⌊∑ e, x e⌋₊ - 1) / 2 := by
  refine ⟨solveStrict_polytime,?_⟩
  intro I h hi
  have hone : (network I h).LPFeasible (fun _ => 1) := by
    refine ⟨fun _ => ⟨zero_le_one,le_rfl⟩,?_⟩
    intro S hS
    have hf := hi.2.2 S hS
    rw [inter_univ] at hf
    simp only [sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast hf
  obtain ⟨y,hy,hf,_⟩ := strictCandidates_spec I h hi _ hone
  obtain ⟨hn,hk,hout,hmin⟩ := bestSolution_spec I h (strictCandidates I) ⟨y,hy,hf⟩
  refine ⟨hn,hk,hout,?_⟩
  intro x hx
  obtain ⟨z,hz,hfz,hc⟩ := strictCandidates_spec I h hi x hx
  have hm := hmin z hz hfz
  unfold solveStrict
  omega

end MAP.Backend
