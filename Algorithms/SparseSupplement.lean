/- SPDX-License-Identifier: Apache-2.0 -/
module

public import SparseJain
public import SparseDuplicate

/-!
# Computing a residual supplement

The two residual problems use common demands three and four, respectively.
Mandatory and optional copies are created before invoking unit-cost
rounding, and only the original paid keys are returned.
-/

@[expose] public section
namespace MAP.Backend.Thin

open Finset Cslib.Multigraph Cslib.WeightedCut Turing.MultiTapeTM

def k (dbl : Bool) : ℕ := if dbl then 4 else 3

def supplement (I : Input) (T M : List ℕ) (dbl : Bool) (p : Face.Point) : List ℕ :=
  back I dbl (unitJain (aux I T M dbl) (k dbl) (dup dbl p))

abbrev SupplementData := (((Input × List ℕ) × List ℕ) × Bool) × Face.Point
abbrev encSupplementData :=
  encProd (encProd (encProd (encProd encInput encNames) encNames) encBool) Face.encPoint

@[fun_prop] theorem k_polytime : ComputableInPolyTime k encBool encNat := by
  unfold k
  fun_prop

@[fun_prop] theorem supplement_polytime :
    ComputableInPolyTime (fun z : SupplementData =>
      supplement z.1.1.1.1 z.1.1.1.2 z.1.1.2 z.1.2 z.2)
      encSupplementData encNames := by
  have base : ComputableInPolyTime (fun z : SupplementData => z)
      encSupplementData encSupplementData := ComputableInPolyTime.id'
  have hi := base.fst'.fst'.fst'.fst'
  have ht := base.fst'.fst'.fst'.snd'
  have hm := base.fst'.fst'.snd'
  have hb := base.fst'.snd'
  have hj := aux_polytime.comp (hi.prod (ht.prod (hm.prod hb)))
  have hp := dup_polytime.comp (hb.prod base.snd')
  have hy := unitJain_polytime.comp ((hj.prod (k_polytime.comp hb)).prod hp)
  exact back_polytime.comp (hi.prod (hb.prod hy))

theorem supplement_sublist (I : Input) (T M : List ℕ) (dbl : Bool) (p : Face.Point) :
    (supplement I T M dbl p).Sublist (I.2.2.map Prod.fst) :=
  back_sublist I dbl _

variable (I : Input) (T M : List ℕ) (dbl : Bool) (p : Face.Point) (h : Valid I)

/-- The selected original labels have positive input value and meet every
residual cut demand. Their number is bounded by twice the copied mass. -/
theorem supplement_spec (hp : p.1.length = I.2.2.length) (hd : 0 < p.2)
    (hb : ∀ e, 0 ≤ Face.decode I h p e ∧ Face.decode I h p e ≤ 1)
    (hs : ∀ S, IsNonTrivialCut S →
      (k dbl : ℝ) ≤
        (↑(a dbl * ((edgeCut (network I h).free S).card +
          (edgeCut (network I h).paid S ∩ selection I.2.2 T).card) +
            (edgeCut (network I h).paid S ∩ selection I.2.2 M).card) : ℝ) +
          d dbl * ∑ e ∈ edgeCut (network I h).paid S, Face.decode I h p e) :
    let P := selection I.2.2 (supplement I T M dbl p)
    (∀ e ∈ P, 0 < Face.decode I h p e) ∧
    (P.card : ℝ) ≤ 2 * d dbl * (∑ e, Face.decode I h p e) ∧
    ∀ S, IsNonTrivialCut S →
      k dbl ≤ a dbl * ((edgeCut (network I h).free S).card +
        (edgeCut (network I h).paid S ∩ selection I.2.2 T).card) +
        (edgeCut (network I h).paid S ∩ selection I.2.2 M).card +
        d dbl * (edgeCut (network I h).paid S ∩ P).card := by
  have hc := project_jain (aux I T M dbl) (aux_valid I h T M dbl) (dup dbl p)
    (original I dbl) (network I h).paid (Face.decode I h p) (d dbl)
    (aux_paid I h T M dbl) (decode_dup I h T M dbl p hp) (sum_original I h dbl)
    (sum_original I h dbl) (k dbl) (dup_length I dbl p hp) hd hb
    (fun S hS => by
      have hh := hs S hS
      rw [← aux_free_cut I h T M dbl S] at hh
      exact hh)
  dsimp only [supplement]
  rw [selection_back I h dbl]
  obtain ⟨hpos,hcost,hcut⟩ := hc
  refine ⟨hpos,hcost,fun S hS => ?_⟩
  rw [← aux_free_cut I h T M dbl S]
  exact hcut S hS

end MAP.Backend.Thin
