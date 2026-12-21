/- SPDX-License-Identifier: Apache-2.0 -/
module

public import SparseClasses
public import SparseSupplement
public import MAP.SparseRound
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Executing the two residual purchases of Appendix D

The first call buys small labels until cuts that avoid fixed labels have
at least three medium labels. The second call fixes the first purchases
and the chosen hitting set. Only small labels still unpurchased receive
positive coordinates in its auxiliary instance.
-/

@[expose] public section
namespace MAP.Backend.Thin

open Finset Cslib.Multigraph Cslib.WeightedCut Turing.MultiTapeTM
open MAP.Sparse (small medium large weight AtThree Designated boundary)

variable (I : Input) (p : Face.Point) (q : ℕ)

def three : List ℕ :=
  supplement I (big I p q) (mid I p q) false (scaled I p q [])

def second (A Z : List ℕ) : List ℕ :=
  supplement I (big I p q ++ A ++ Z)
    ((mid I p q).filter fun i => decide (i ∉ Z)) true (scaled I p q A)

@[fun_prop] theorem three_polytime :
    ComputableInPolyTime (fun z : (Input × Face.Point) × ℕ => three z.1.1 z.1.2 z.2)
      encThreshold encNames := by
  have base : ComputableInPolyTime (fun z : (Input × Face.Point) × ℕ => z)
      encThreshold encThreshold := ComputableInPolyTime.id'
  have ha := ((base.fst'.fst'.prod big_polytime).prod mid_polytime).prod
    (ComputableInPolyTime.const (encOut := encBool) false)
  have hs := scaled_polytime.comp (base.prod (ComputableInPolyTime.const []))
  have hw := supplement_polytime.comp (ha.prod hs)
  dsimp only [Function.comp_def] at hw
  exact hw

abbrev SecondData := (((Input × Face.Point) × ℕ) × List ℕ) × List ℕ
abbrev encSecondData := encProd (encProd encThreshold encNames) encNames

@[fun_prop] theorem second_polytime :
    ComputableInPolyTime (fun z : SecondData =>
      second z.1.1.1.1 z.1.1.1.2 z.1.1.2 z.1.2 z.2) encSecondData encNames := by
  have base : ComputableInPolyTime (fun z : SecondData => z)
      encSecondData encSecondData := ComputableInPolyTime.id'
  have hk := base.fst'.fst'
  have hl := (ComputableInPolyTime.listAppend encNat).comp
    ((big_polytime.comp hk).prod base.fst'.snd')
  have ht := (ComputableInPolyTime.listAppend encNat).comp (hl.prod base.snd')
  have hp := ComputableInPolyTime.fst encSecondData encNat
  have he := ComputableInPolyTime.snd encSecondData encNat
  have hm := ComputableInPolyTime.filterWithInput
    (test := fun z : SecondData => fun i => decide (i ∉ z.2)) (mid_polytime.comp hk)
    (ComputableInPolyTime.decide_not (ComputableInPolyTime.decide_mem hp.snd' he))
  have ha := ((base.fst'.fst'.fst'.fst'.prod ht).prod hm).prod
    (ComputableInPolyTime.const (encOut := encBool) true)
  have hw := supplement_polytime.comp (ha.prod (scaled_polytime.comp base.fst'))
  dsimp only [Function.comp_def] at hw
  exact hw

theorem three_sublist : (three I p q).Sublist (I.2.2.map Prod.fst) :=
  supplement_sublist _ _ _ _ _

theorem second_sublist (A Z : List ℕ) : (second I p q A Z).Sublist (I.2.2.map Prod.fst) :=
  supplement_sublist _ _ _ _ _

private theorem quarter (hq : 4 ≤ q) :
    0 < 1 / (q : ℝ) ∧ 1 / (q : ℝ) ≤ 1 / 4 := by
  have ht : (4 : ℝ) ≤ q := by exact_mod_cast hq
  exact ⟨one_div_pos.mpr (lt_of_lt_of_le (by norm_num) ht),
    one_div_le_one_div_of_le (by norm_num) ht⟩

variable (A Z : List ℕ) (h : Valid I) (hp : p.1.length = I.2.2.length) (hd : 0 < p.2)
    (hx : (network I h).LPFeasible (Face.decode I h p)) (hq : 4 ≤ q)

local notation "X" => Face.decode I h p
local notation "G" => network I h
local notation "τ" => (1 / (q : ℝ))
local notation "B" => selection (Prod.snd (Prod.snd I)) A
local notation "C" => selection (Prod.snd (Prod.snd I)) Z

include hp hd hx hq

private theorem scaled_supplement (T M : List ℕ) (dbl : Bool)
    (hs : ∀ S, IsNonTrivialCut S →
      (k dbl : ℝ) ≤
        (↑(a dbl * ((edgeCut (G).free S).card + (edgeCut (G).paid S ∩ selection I.2.2 T).card) +
            (edgeCut (G).paid S ∩ selection I.2.2 M).card) : ℝ) +
          d dbl * ∑ e ∈ edgeCut (G).paid S ∩ (small X τ \ B), X e / τ) :
    let P := selection I.2.2 (supplement I T M dbl (scaled I p q A))
    P ⊆ small X τ \ B ∧
    (P.card : ℝ) ≤ 2 * d dbl * (∑ e ∈ small X τ \ B, X e / τ) ∧
    ∀ S, IsNonTrivialCut S →
      k dbl ≤ a dbl * ((edgeCut (G).free S).card + (edgeCut (G).paid S ∩ selection I.2.2 T).card) +
        (edgeCut (G).paid S ∩ selection I.2.2 M).card + d dbl * (edgeCut (G).paid S ∩ P).card := by
  have he := scaled_decode I p q h hp hd hx hq A
  have hb (e : Entry I.2.2) : 0 ≤ Face.decode I h (scaled I p q A) e ∧
      Face.decode I h (scaled I p q A) e ≤ 1 := by
    rw [he]
    split
    next hi => exact Sparse.small_box X τ (quarter q hq).1 e (mem_sdiff.mp hi).1
    exact ⟨le_rfl,zero_le_one⟩
  obtain ⟨hpos,hcost,hcut⟩ :=
    supplement_spec I T M dbl (scaled I p q A) h (scaled_length _ _ _ _) hd hb
      (fun S hS => by simp only [he,sum_ite_mem]; exact hs S hS)
  refine ⟨?_,?_,hcut⟩
  · intro e he'
    by_contra hn
    have hu := hpos e he'
    rw [he,ite_eq_right hn] at hu
    exact lt_irrefl _ hu
  · simpa only [he,sum_ite_mem,univ_inter] using hcost

/-- The first purchase has the cost and cut guarantee of
`MAP.Sparse.get_three`. -/
theorem three_spec :
    let P := selection I.2.2 (three I p q)
    P ⊆ small X τ ∧ AtThree G X τ P ∧ (P.card : ℝ) ≤ 2 * weight X τ := by
  obtain ⟨ht,ht'⟩ := quarter q hq
  have he : selection I.2.2 [] = ∅ := by ext; simp
  have hs := scaled_supplement I p q [] h hp hd hx hq (big I p q) (mid I p q) false
  rw [big_spec I p q h hp hd hx hq,mid_spec I p q h hp hd hx hq,he,sdiff_empty] at hs
  obtain ⟨ha,hc,hcut⟩ := hs (Sparse.three_cut G X τ hx ht ht')
  refine ⟨ha,Sparse.atThree_of_cut G X τ _ hcut,?_⟩
  simpa only [three,d,Bool.false_eq_true,ite_false,Nat.cast_one,mul_one,Sparse.weight] using hc

/-- After hitting the designated cuts, the second purchase meets the
demand-four constraints with two copies of every purchased small label. -/
theorem second_spec (_ha : B ⊆ small X τ) (h3 : AtThree G X τ B)
    (_hz : C ⊆ medium X τ)
    (hhit : ∀ S, Designated G X τ B S → (boundary G X τ S ∩ C).Nonempty) :
    let R := selection I.2.2 (second I p q A Z)
    R ⊆ small X τ \ B ∧
    (R.card : ℝ) ≤ 2 * (↑(2 : ℕ) : ℝ) * (∑ e ∈ small X τ \ B, X e / τ) ∧
    ∀ S, IsNonTrivialCut S →
      4 ≤ 2 * ((edgeCut (G).free S).card + (edgeCut (G).paid S ∩ (large X τ ∪ B ∪ C)).card) +
        (edgeCut (G).paid S ∩ (medium X τ \ C)).card + 2 * (edgeCut (G).paid S ∩ R).card := by
  obtain ⟨ht,ht'⟩ := quarter q hq
  have he : selection I.2.2 ((mid I p q).filter fun i => decide (i ∉ Z)) =
      medium X τ \ C := by
    rw [← mid_spec I p q h hp hd hx hq]
    ext e
    simp
  have hs := scaled_supplement I p q A h hp hd hx hq (big I p q ++ A ++ Z)
    ((mid I p q).filter fun i => decide (i ∉ Z)) true
  rw [selection_append,selection_append,big_spec I p q h hp hd hx hq,he] at hs
  exact hs (Sparse.four_cut G X τ hx ht ht' h3 hhit)

end MAP.Backend.Thin
