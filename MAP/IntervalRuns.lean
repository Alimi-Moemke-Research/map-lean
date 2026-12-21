/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.TwoPriceSolver
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Data.Finset.Max

/-!
# Comparing prefix runs in polynomial time

For each paid key, form the prefix through that key in order of decreasing
price and then increasing key. This uses only binary comparisons and list
filters. Include the full eligible set even if there are no paid rows.
Score each output by the cost of the missing half-links and take the first
output of maximum score.
-/

@[expose] public section
namespace MAP.Backend

open Finset WCut Cslib.Complexity Turing.MultiTapeTM

abbrev IntervalInput := UniformInput × List ℕ × Weights
abbrev encIntervalInput := encProd encUniformInput (encProd encNames encWeights)

def intervalPrefix (H Z : List ℕ) (W : Weights) (i : ℕ) : List ℕ :=
  (available H Z).filter fun j =>
    decide (lookupW W i < lookupW W j ∨ lookupW W i = lookupW W j ∧ j ≤ i)

def intervalSets (d : IntervalInput) : List (List ℕ) :=
  available d.1.1.2.2 d.2.1 ::
    (d.1.1.1.2.2.map Prod.fst).map (intervalPrefix d.1.1.2.2 d.2.1 d.2.2)

def intervalRun (d : IntervalInput) (A : List ℕ) : List ℕ :=
  roundUniform (priceInput d.1.1.1 d.1.1.2.1 d.1.1.2.2 d.2.1 A d.1.2)

def savedW (I : Input) (H ys : List ℕ) (W : Weights) : ℕ :=
  (((I.2.2.map Prod.fst).filter fun i => decide (i ∈ H ∧ i ∉ ys)).map (lookupW W)).sum

def intervalScore (d : IntervalInput) (ys : List ℕ) : ℕ :=
  savedW d.1.1.1 d.1.1.2.2 ys d.2.2

def intervalRuns (d : IntervalInput) : List (List ℕ) :=
  (intervalSets d).map (intervalRun d)

def intervalWinners (d : IntervalInput) : List (List ℕ) :=
  (intervalRuns d).filter fun ys =>
    (intervalRuns d).all fun zs => decide (intervalScore d zs ≤ intervalScore d ys)

def roundInterval (d : IntervalInput) : List ℕ :=
  (intervalWinners d).headD []

theorem intervalSets_polytime :
    ComputableInPolyTime intervalSets encIntervalInput (encList encNames) := by
  have hA : ComputableInPolyTime (fun d : IntervalInput => available d.1.1.2.2 d.2.1)
      encIntervalInput encNames := by unfold available; fun_prop
  have hk : ComputableInPolyTime (fun d : IntervalInput => d.1.1.1.2.2.map Prod.fst)
      encIntervalInput encNames := by fun_prop
  have hd := ComputableInPolyTime.fst encIntervalInput encNat
  have p := ComputableInPolyTime.fst (encProd encIntervalInput encNat) encNat
  have j := ComputableInPolyTime.snd (encProd encIntervalInput encNat) encNat
  have w := p.fst'.snd'.snd'
  have wi := lookupW_polytime.comp (w.prod p.snd')
  have wj := lookupW_polytime.comp (w.prod j)
  have ht := ComputableInPolyTime.decide_or (ComputableInPolyTime.binary_lt' wi wj)
    (ComputableInPolyTime.decide_and (ComputableInPolyTime.decide_eq' wi wj)
      (ComputableInPolyTime.binary_le' j p.snd'))
  have hp := ComputableInPolyTime.filterWith ht ComputableInPolyTime.id' (hA.comp hd)
  have hv := ComputableInPolyTime.mapWithInput
    (f := fun d : IntervalInput => intervalPrefix d.1.1.2.2 d.2.1 d.2.2) hk hp
  exact (ComputableInPolyTime.cons encNames).comp (hA.prod hv)

theorem intervalRun_polytime :
    ComputableInPolyTime (fun x : IntervalInput × List ℕ => intervalRun x.1 x.2)
      (encProd encIntervalInput encNames) encNames := by
  unfold intervalRun
  apply roundUniform_polytime.comp
  unfold priceInput available
  fun_prop

theorem intervalScore_polytime :
    ComputableInPolyTime (fun x : IntervalInput × List ℕ => intervalScore x.1 x.2)
      (encProd encIntervalInput encNames) encNat := by
  unfold intervalScore savedW
  fun_prop

theorem intervalRuns_polytime :
    ComputableInPolyTime intervalRuns encIntervalInput (encList encNames) :=
  ComputableInPolyTime.mapWithInput (encA := encNames) (f := intervalRun)
    intervalSets_polytime intervalRun_polytime

theorem interval_polytime :
    ComputableInPolyTime roundInterval encIntervalInput encNames := by
  have p := ComputableInPolyTime.fst encIntervalInput encNames
  have q := ComputableInPolyTime.fst (encProd encIntervalInput encNames) encNames
  have r := ComputableInPolyTime.snd (encProd encIntervalInput encNames) encNames
  have ht := ComputableInPolyTime.binary_le' (intervalScore_polytime.comp (q.fst'.prod r))
    (intervalScore_polytime.comp q)
  have hall := ComputableInPolyTime.allWith ht ComputableInPolyTime.id'
    (intervalRuns_polytime.comp p)
  have hf := ComputableInPolyTime.filterWith hall ComputableInPolyTime.id' intervalRuns_polytime
  exact (ComputableInPolyTime.headD (encA := encNames) []).comp hf

theorem savedW_eq (I : Input) (h : Valid I) (H ys : List ℕ) (W : Weights)
    (c : Entry I.2.2 → ℝ)
    (hc : ∀ e ∈ removed I H ys, c e = (lookupW W e.val.1 : ℝ)) :
    (savedW I H ys W : ℝ) = ∑ e ∈ removed I H ys, c e := by
  let L := (I.2.2.map Prod.fst).filter fun i => decide (i ∈ H ∧ i ∉ ys)
  have hn : L.Nodup := h.2.1.filter _
  have hs : ∀ k ∈ L, k ∈ I.2.2.map Prod.fst := fun k hk => (List.mem_filter.mp hk).1
  have he : selection I.2.2 L = removed I H ys := by
    ext e
    simp [L,removed,key_mem e]
  change ((L.map (lookupW W)).sum : ℝ) = _
  rw [← List.sum_toFinset _ hn,← selection_image hs,he,sum_image (key_injective h.2).injOn,
    Nat.cast_sum]
  exact sum_congr rfl fun e he' => (hc e he').symm

private theorem mem_intervalWinners (d : IntervalInput) (ys : List ℕ) :
    ys ∈ intervalWinners d ↔
      ys ∈ intervalRuns d ∧ ∀ zs ∈ intervalRuns d, intervalScore d zs ≤ intervalScore d ys := by
  simp only [intervalWinners,List.mem_filter,List.all_eq_true,decide_eq_true_eq]

/-- Every input has a candidate and the chosen output saves at least as
much as the output for any candidate, including the full eligible set. -/
theorem interval_spec (d : IntervalInput) :
    (∃ A ∈ intervalSets d, roundInterval d = intervalRun d A) ∧
    ∀ A ∈ intervalSets d,
      savedW d.1.1.1 d.1.1.2.2 (intervalRun d A) d.2.2 ≤
        savedW d.1.1.1 d.1.1.2.2 (roundInterval d) d.2.2 := by
  have hn : (intervalRuns d).toFinset.Nonempty := by
    exact ⟨_,List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨available d.1.1.2.2 d.2.1,List.mem_cons_self,rfl⟩)⟩
  obtain ⟨ys,hy,hm⟩ := Finset.exists_max_image _ (intervalScore d) hn
  have hw : ys ∈ intervalWinners d :=
    (mem_intervalWinners d ys).mpr ⟨List.mem_toFinset.mp hy,
      fun zs hz => hm zs (List.mem_toFinset.mpr hz)⟩
  have hz : roundInterval d ∈ intervalWinners d := by
    unfold roundInterval
    cases he : intervalWinners d with
    | nil => exact False.elim (List.ne_nil_of_mem hw he)
    | cons => exact List.mem_cons_self
  obtain ⟨hr,hs⟩ := (mem_intervalWinners d _).mp hz
  obtain ⟨A,hA,hout⟩ := List.mem_map.mp hr
  exact ⟨⟨A,hA,hout.symm⟩,fun B hB => hs _ (List.mem_map.mpr ⟨B,hB,rfl⟩)⟩

end MAP.Backend
