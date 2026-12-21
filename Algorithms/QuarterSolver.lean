/- SPDX-License-Identifier: Apache-2.0 -/
module

public import HalfSolver
public import EvenSolver
public import QuarterWeights
public import MAP.RoundIso

/-!
# Rounding a supplied quarter-integral vector

The input gives four times the paid vector in the original key space.
The first pass uses a common table with separate tags for free and paid
edges. The second pass uses only paid keys in the original table.
-/

@[expose] public section
namespace MAP.Backend

open Finset MAP.EvenCuts WCut Cslib.Complexity Turing.MultiTapeTM

abbrev QuarterInput := Input × Weights
abbrev encQuarterInput := encProd encInput encWeights

def quarterJob (d : QuarterInput) : Job :=
  (((d.1.1,combinedTable d.1),quarterWeights d.1 d.2),8)

def roundQuarter (d : QuarterInput) : List ℕ :=
  let Z := roundWeights (quarterJob d)
  roundHalf (d.1,levelKeys d.1 Z 4,levelKeys d.1 Z 2)

theorem quarterJob_polytime :
    ComputableInPolyTime quarterJob encQuarterInput encJob := by
  have i := ComputableInPolyTime.fst encInput encWeights
  exact ((i.fst'.prod (combinedTable_polytime.comp i)).prod quarterWeights_polytime).prod
    (ComputableInPolyTime.const 8)

theorem roundQuarter_polytime :
    ComputableInPolyTime roundQuarter encQuarterInput encNames := by
  have i := ComputableInPolyTime.fst encInput encWeights
  have w := i.prod (roundWeights_polytime.comp quarterJob_polytime)
  have pick (k : ℕ) := levelKeys_polytime.comp (w.prod (ComputableInPolyTime.const k))
  exact roundHalf_polytime.comp (i.prod ((pick 4).prod (pick 2)))

theorem quarter_representation (I : Input) (h : Valid I) (x : Entry I.2.2 → ℝ) :
    ∃ W : Weights, ∀ e : Entry I.2.2,
      lookupW W e.val.1 = Quarter.weight (F := Entry I.2.1) x (.inr e) := by
  obtain ⟨W,hw⟩ := weights_representable h.2
    (fun e => Quarter.weight (F := Entry I.2.1) x (.inr e))
  exact ⟨W,congrFun hw⟩

theorem quarter_integral_polytime :
    ComputableInPolyTime roundQuarter encQuarterInput encNames ∧
    ∀ (I : Input) (h : Valid I) (W : Weights) (x : Entry I.2.2 → ℝ),
      (network I h).LPFeasible x → Quarter.QuarterIntegral x →
      (∀ e : Entry I.2.2, lookupW W e.val.1 =
        Quarter.weight (F := Entry I.2.1) x (.inr e)) →
      let ys := roundQuarter (I,W)
      ys.Nodup ∧ (∀ i ∈ ys, i ∈ I.2.2.map Prod.fst) ∧
      (network I h).Feasible (selection I.2.2 ys) ∧ (ys.length : ℝ) ≤ Quarter.price x := by
  refine ⟨roundQuarter_polytime,?_⟩
  intro I h W x hx hq hw
  let a := combinedEquiv I h
  let w := fun e : Entry (combinedTable I) => lookupW (quarterWeights I W) e.val.1
  let Z := roundWeights (quarterJob (I,W))
  let z := fun e => lookupW Z (a e).val.1
  have he : ∀ i, w (a i) = Quarter.weight x i := lookupW_quarterWeights I W h x hw
  have hg : ∀ i, endpoints (combined_valid I h) (a i) = Half.ends (network I h) i :=
    combined_endpoints I h
  have hs : Safe (endpoints (combined_valid I h)) w 8 :=
    (safe_relabel a hg he).mp (Quarter.safe _ x hx hq)
  have hf : Finished (Half.ends (network I h)) (Quarter.weight x) z 8 :=
    (run_spec (quarterJob (I,W)) (combined_valid I h) (show 4 ∣ 8 by decide) hs).relabel
      a hg he
  obtain ⟨hy,hf',_⟩ := Quarter.finished_half _ x hq hf
  have ho : selection I.2.2 (levelKeys I Z 4) = Half.ones (Quarter.decode z) := by
    ext e
    rw [mem_levelKeys,Half.mem_ones,Quarter.decode]
    change z (.inr e) = 4 ↔ (z (.inr e) : ℝ) / 4 = 1
    rw [div_eq_iff (by norm_num : (4 : ℝ) ≠ 0),one_mul]
    norm_cast
  have hh : selection I.2.2 (levelKeys I Z 2) = Half.halves (Quarter.decode z) := by
    ext e
    rw [mem_levelKeys,Half.mem_halves,Quarter.decode]
    change z (.inr e) = 2 ↔ (z (.inr e) : ℝ) / 4 = 1 / 2
    rw [div_eq_iff (by norm_num : (4 : ℝ) ≠ 0), show (1 : ℝ) / 2 * 4 = 2 by norm_num]
    norm_cast
  obtain ⟨hn,hk,hfeas,_,hc⟩ := half_integral_polytime.2 I h _ _ _ hf' hy ho hh
  refine ⟨hn,hk,hfeas,?_⟩
  have hcard := selection_card h.2 hn hk
  rw [← hcard] at hc
  exact hcard ▸ Quarter.finished_bound _ x hq hf hc

end MAP.Backend
