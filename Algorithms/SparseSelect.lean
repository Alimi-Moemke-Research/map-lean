/- SPDX-License-Identifier: Apache-2.0 -/
module

public import SparseClasses
public import SparseDyadic
public import SelectSolution
public import FastSolver
public import MAP.SparseBound
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Appendix D. A single solution for all averaging bounds

Compare the fast solution with the solutions at all sampled thresholds.
For small branching excess, the averaging estimate supplies a suitable
threshold for each n. For large branching excess, the fast solution
already meets the estimate. The comparison itself does not depend on n.
-/

@[expose] public section
namespace MAP.Backend.Thin

open Finset MAP.Sparse Turing.MultiTapeTM

variable (f : Input → Face.Point → ℕ → List ℕ)

/-- The guarantee required of the solver at one threshold. -/
def ThresholdSpec : Prop :=
  ∀ (I : Input) (p : Face.Point) (q : ℕ) (h : Valid I),
    (network I h).IsInstance → p.1.length = I.2.2.length → 0 < p.2 →
    (network I h).LPFeasible (Face.decode I h p) → 4 ≤ q →
    let G := network I h
    let x := Face.decode I h p
    let t := 1 / (q : ℝ)
    let ys := f I p q
    ys.Nodup ∧ (∀ k ∈ ys, k ∈ I.2.2.map Prod.fst) ∧
      G.Feasible (selection I.2.2 ys) ∧
      (ys.length : ℝ) ≤ 13 / 9 * m G + P G x + N G x t +
        5 * excess G x / (3 * t) + 6 * weight x t

def solveWith (z : Input × Face.Point) : List ℕ :=
  bestSolution z.1 (solveFast z.1 :: (denoms z.2).map (f z.1 z.2))

theorem solveWith_polytime
    (htime : ComputableInPolyTime (fun z : (Input × Face.Point) × ℕ =>
      f z.1.1 z.1.2 z.2) encThreshold encNames) :
    ComputableInPolyTime (solveWith f) (encProd encInput Face.encPoint) encNames := by
  have hi := ComputableInPolyTime.fst encInput Face.encPoint
  have hd := denoms_polytime.comp (ComputableInPolyTime.snd encInput Face.encPoint)
  have hy := ComputableInPolyTime.mapWithInput
    (f := fun (z : Input × Face.Point) q => f z.1 z.2 q) hd htime
  have hc := ComputableInPolyTime.cons' (solveFast_polytime.comp hi) hy
  have hbest := bestSolution_polytime.comp (hi.prod hc)
  unfold solveWith
  simpa only [Function.comp_def] using hbest

/-- The output is feasible and satisfies all positive-index bounds simultaneously. -/
theorem solveWith_spec (hf : ThresholdSpec f) (I : Input) (p : Face.Point) (h : Valid I)
    (hi : (network I h).IsInstance) (hp : p.1.length = I.2.2.length) (hd : 0 < p.2)
    (hx : (network I h).LPFeasible (Face.decode I h p)) :
    let G := network I h
    let x := Face.decode I h p
    let ys := solveWith f (I,p)
    ys.Nodup ∧ (∀ k ∈ ys, k ∈ I.2.2.map Prod.fst) ∧
      G.Feasible (selection I.2.2 ys) ∧
      ∀ n : ℕ, 0 < n →
        (ys.length : ℝ) ≤ 13 / 9 * (∑ e, x e) + P G x +
          32 * (∑ e, x e) / n + 10 * (2 : ℝ) ^ (n + 2) * excess G x := by
  let G := network I h
  let x := Face.decode I h p
  let Y := solveFast I :: (denoms p).map (f I p)
  obtain ⟨hu,hk,hfast,hbudget⟩ := fast_polytime.2 I h hi
  obtain ⟨hnodup,hkeys,hfeas,hmin⟩ := bestSolution_spec I h Y
    ⟨solveFast I,List.mem_cons_self,hfast⟩
  refine ⟨hnodup,hkeys,hfeas,?_⟩
  intro n hn
  change ((bestSolution I Y).length : ℝ) ≤
    13 / 9 * (∑ e, x e) + P G x + 32 * (∑ e, x e) / n + 10 * (2 : ℝ) ^ (n + 2) * excess G x
  obtain ⟨hpos,hm,hξ,hv⟩ := lp_bounds hi hx
  by_cases hb : (P G x : ℝ) ≤ ∑ e, x e
  · obtain ⟨q,hq,_,_,ha⟩ := denoms_spec I h hi p hp hd hx hn
    obtain ⟨hu',hk',hf',hcost⟩ := hf I p q h hi hp hd hx (denoms_ge hq)
    have hlen := hmin (f I p q)
      (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨q,hq,rfl⟩)) hf'
    rw [selection_card h.2 hu' hk'] at hlen
    refine le_trans (Nat.cast_le.mpr hlen) ?_
    have hc : ((Fintype.card (Vtx I) : ℝ) + 12 * (BasicPoint.support x).card) / n ≤
        32 * (∑ e, x e) / n :=
      div_le_div_of_nonneg_right (by linarith only [hv,hm,hb,support_card_le G x hi.2.1])
        (Nat.cast_nonneg n)
    linarith only [hcost,ha,hc,hm]
  · have hlen := hmin (solveFast I) List.mem_cons_self hfast
    rw [selection_card h.2 hu hk] at hlen
    have hc : 2 * (bestSolution I Y).length ≤ 3 * ⌊∑ e, x e⌋₊ := by
      have hh := hlen.trans (hbudget x hx)
      omega
    have hreal : 2 * ((bestSolution I Y).length : ℝ) ≤ 3 * (⌊∑ e, x e⌋₊ : ℝ) := by
      exact_mod_cast hc
    have her : 0 ≤ 32 * (∑ e, x e) / n := by positivity
    have hex : 0 ≤ 10 * (2 : ℝ) ^ (n + 2) * excess G x := by positivity
    linarith only [hreal,Nat.floor_le hpos.le,hb,hpos,her,hex]

end MAP.Backend.Thin
