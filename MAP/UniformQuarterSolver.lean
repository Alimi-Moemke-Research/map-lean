/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuarterSolver
public import MAP.UniformSolver
public import MAP.UniformQuarter
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Tactic.NormNum

/-!
# Polynomial-time quarter-integral rounding for even uniform demand

The input gives four times the paid vector under the original keys
and the demand in binary. Count the two odd weight classes on the
paid rows. When there are fewer threes than ones, increase each three
to four. Round the resulting capacities at threshold 4q, decode the
two positive levels, and invoke uniform half-integral rounding.
-/

@[expose] public section
namespace MAP.Backend

open Finset MAP.EvenCuts WCut Cslib.Complexity Turing.MultiTapeTM

abbrev UniformQuarterInput := QuarterInput × ℕ
abbrev encUniformQuarterInput := encProd encQuarterInput encNat

def originalLevel (d : QuarterInput) (k : ℕ) :=
  levelKeys d.1 (quarterWeights d.1 d.2) k

def preprocessWeights (d : QuarterInput) : Weights :=
  if decide ((originalLevel d 3).length < (originalLevel d 1).length) then
    updated d.1.2.2 d.2 ([],originalLevel d 3)
  else d.2

def uniformQuarterJob (d : UniformQuarterInput) : Job :=
  (((d.1.1.1,combinedTable d.1.1),quarterWeights d.1.1 (preprocessWeights d.1)),4 * d.2)

def roundUniformQuarter (d : UniformQuarterInput) : List ℕ :=
  let Z := roundWeights (uniformQuarterJob d)
  roundUniform ((d.1.1,levelKeys d.1.1 Z 4,levelKeys d.1.1 Z 2),d.2)

theorem originalLevel_polytime (k : ℕ) :
    ComputableInPolyTime (fun d => originalLevel d k) encQuarterInput encNames := by
  have i := ComputableInPolyTime.fst encInput encWeights
  exact levelKeys_polytime.comp ((i.prod quarterWeights_polytime).prod
    (ComputableInPolyTime.const k))

theorem preprocessWeights_polytime :
    ComputableInPolyTime preprocessWeights encQuarterInput encWeights := by
  have i := ComputableInPolyTime.fst encInput encWeights
  have w := ComputableInPolyTime.snd encInput encWeights
  have hc (k : ℕ) := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length encNat (encL := encNames)).comp (originalLevel_polytime k))
  have test := ComputableInPolyTime.binary_lt.comp ((hc 3).prod (hc 1))
  have inc := updated_polytime.comp ((i.snd'.snd'.prod w).prod
    ((ComputableInPolyTime.const []).prod (originalLevel_polytime 3)))
  exact test.ite inc w

theorem uniformQuarterJob_polytime :
    ComputableInPolyTime uniformQuarterJob encUniformQuarterInput encJob := by
  have d := ComputableInPolyTime.fst encQuarterInput encNat
  have q := ComputableInPolyTime.snd encQuarterInput encNat
  have i := d.fst'
  have w := quarterWeights_polytime.comp (i.prod (preprocessWeights_polytime.comp d))
  have k := ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 4).prod q)
  exact ((i.fst'.prod (combinedTable_polytime.comp i)).prod w).prod k

theorem roundUniformQuarter_polytime :
    ComputableInPolyTime roundUniformQuarter encUniformQuarterInput encNames := by
  have i := (ComputableInPolyTime.fst encQuarterInput encNat).fst'
  have q := ComputableInPolyTime.snd encQuarterInput encNat
  have w := i.prod (even_rounding_polytime.1.comp uniformQuarterJob_polytime)
  have pick (k : ℕ) := levelKeys_polytime.comp (w.prod (ComputableInPolyTime.const k))
  exact uniform_even_polytime.1.comp ((i.prod ((pick 4).prod (pick 2))).prod q)

variable (I : Input) (h : Valid I) (W : Weights) (x : Entry I.2.2 → ℝ)

include h in
theorem originalLevel_card (k : ℕ) :
    (originalLevel (I,W) k).length = (selection I.2.2 (originalLevel (I,W) k)).card := by
  have hs := levelKeys_sublist I (quarterWeights I W) k
  exact (selection_card h.2 (h.2.1.sublist hs) (fun _ hi => hs.subset hi)).symm

include h in
theorem preprocessWeights_spec (hi : Quarter.QuarterIntegral x)
    (hw : ∀ e : Entry I.2.2, lookupW W e.val.1 =
      Quarter.weight (F := Entry I.2.1) x (.inr e)) (e : Entry I.2.2) :
    lookupW (preprocessWeights (I,W)) e.val.1 =
      Quarter.weight (F := Entry I.2.1) (Quarter.preprocess x) (.inr e) := by
  have hh : selection I.2.2 (originalLevel (I,W) 3) = Quarter.highs x := by
    ext a
    rw [originalLevel,mem_levelKeys,lookupW_quarterWeights_paid,hw,Quarter.mem_highs]
    rcases hi a with h|h|h|h|h <;> norm_num [Quarter.weight,h]
  have hl : selection I.2.2 (originalLevel (I,W) 1) = Quarter.lows x := by
    ext a
    rw [originalLevel,mem_levelKeys,lookupW_quarterWeights_paid,hw,Quarter.mem_lows]
    rcases hi a with h|h|h|h|h <;> norm_num [Quarter.weight,h]
  have he : e.val.1 ∈ originalLevel (I,W) 3 ↔ x e = 3/4 := by
    rw [← mem_selection,hh,Quarter.mem_highs]
  simp only [preprocessWeights,decide_eq_true_eq,originalLevel_card I h W,hh,hl,
    Quarter.preprocess]
  split
  · rw [lookupW_updated]
    simp only [value,List.not_mem_nil,ite_false,he,hw]
    rcases hi e with h|h|h|h|h <;> norm_num [Quarter.weight,Quarter.raiseHigh,h]
  · exact hw e

private theorem first_support {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq F] [DecidableEq E] (G : Network V F E) (x : E → ℝ)
    {q : ℕ} (hi : Quarter.QuarterIntegral x) {z : F ⊕ E → ℕ}
    (hf : Finished (Half.ends G) (Quarter.weight (Quarter.preprocess x)) z (4 * q))
    {e : E} (he : 0 < Quarter.decode z e) : 0 < x e := by
  obtain ⟨D,P,_,hu,_,_,rfl⟩ := hf
  rw [Quarter.decode_change _ (Quarter.preprocess_integral x hi) hu] at he
  rcases hi e with h|h|h|h|h
  · have hz : Quarter.preprocess x e = 0 := by
      unfold Quarter.preprocess
      split <;> norm_num [Quarter.raiseHigh,h]
    norm_num [hz] at he
  all_goals norm_num [h]

/-- Polynomial running time, feasibility at the supplied even demand,
the sharper price bound on the original input, and support preservation. -/
theorem uniform_quarter_polytime :
    ComputableInPolyTime roundUniformQuarter encUniformQuarterInput encNames ∧
    ∀ (I : Input) (h : Valid I) (W : Weights) (q : ℕ) (x : Entry I.2.2 → ℝ),
      2 ∣ q → (network I h).UniformLP q x → Quarter.QuarterIntegral x →
      (∀ e : Entry I.2.2, lookupW W e.val.1 =
        Quarter.weight (F := Entry I.2.1) x (.inr e)) →
      let ys := roundUniformQuarter ((I,W),q)
      ys.Nodup ∧ (∀ i ∈ ys, i ∈ I.2.2.map Prod.fst) ∧
      (network I h).UniformFeasible q (selection I.2.2 ys) ∧
      (ys.length : ℝ) ≤ Quarter.sharperPrice x ∧
      ∀ e ∈ selection I.2.2 ys, 0 < x e := by
  refine ⟨roundUniformQuarter_polytime,?_⟩
  intro I h W q x hq hx hi hw
  let y := Quarter.preprocess x
  have hy : Quarter.QuarterIntegral y := Quarter.preprocess_integral x hi
  have hlp : (network I h).UniformLP q y := Quarter.uniform_preprocess_feasible _ x hx
  let a := combinedEquiv I h
  let U := quarterWeights I (preprocessWeights (I,W))
  let w := fun e : Entry (combinedTable I) => lookupW U e.val.1
  let Z := roundWeights (uniformQuarterJob ((I,W),q))
  let z := fun e => lookupW Z (a e).val.1
  have he : ∀ i, w (a i) = Quarter.weight y i :=
    lookupW_quarterWeights I _ h y (preprocessWeights_spec I h W x hi hw)
  have hg : ∀ i, endpoints (combined_valid I h) (a i) = Half.ends (network I h) i :=
    combined_endpoints I h
  have hs : Safe (endpoints (combined_valid I h)) w (4 * q) :=
    (safe_relabel a hg he).mp (Quarter.uniform_safe _ y hlp hy)
  have hf : Finished (Half.ends (network I h)) (Quarter.weight y) z (4 * q) :=
    (even_rounding_polytime.2 _ _ U (4 * q) (combined_valid I h) (dvd_mul_right 4 q)
      w (fun _ => rfl) hs).2.relabel a hg he
  obtain ⟨hh,hf',hz⟩ := Quarter.uniform_finished_half _ y hy hf
  have ho : selection I.2.2 (levelKeys I Z 4) = Half.ones (Quarter.decode z) := by
    ext e
    rw [mem_levelKeys,Half.mem_ones,Quarter.decode]
    change z (.inr e) = 4 ↔ (z (.inr e) : ℝ) / 4 = 1
    rw [div_eq_iff (by norm_num : (4 : ℝ) ≠ 0),one_mul]
    norm_cast
  have hh' : selection I.2.2 (levelKeys I Z 2) = Half.halves (Quarter.decode z) := by
    ext e
    rw [mem_levelKeys,Half.mem_halves,Quarter.decode]
    change z (.inr e) = 2 ↔ (z (.inr e) : ℝ) / 4 = 1 / 2
    rw [div_eq_iff (by norm_num : (4 : ℝ) ≠ 0),show (1 : ℝ) / 2 * 4 = 2 by norm_num]
    norm_cast
  obtain ⟨hn,hk,hfeas,_,hc,hsup⟩ := uniform_even_polytime.2 I h _ _ q _ hq hf' hh ho hh'
  refine ⟨hn,hk,hfeas,?_,fun e he => first_support _ x hi hf (hsup e he)⟩
  have hcard := selection_card h.2 hn hk
  rw [← hcard] at hc
  rw [← Quarter.price_preprocess]
  exact hcard ▸ (Quarter.uniform_finished_correct _ y hy hf hh
    (fun e => hz (.inr e))).2 _ hc

end MAP.Backend
