/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuarterTable
public import WeightTable
public import MAP.Quarter
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Encoding quarter-integral weights on the combined table

At scale four, every free label has weight four. The paid weights are
supplied under their original keys and transferred to the tagged keys.
After the first rounding, filtering the paid labels by weight four or
two gives the ones and halves for the second rounding.
-/

@[expose] public section
namespace MAP.Backend

open Finset WCut Cslib.Complexity Turing.MultiTapeTM

def quarterWeights (I : Input) (W : Weights) : Weights :=
  I.2.1.map (fun f => (freeTag f.1,4)) ++
    I.2.2.map (fun e => (paidTag e.1,lookupW W e.1))

/-- Read off the original paid keys with a specified weight in a tagged table. -/
def levelKeys (I : Input) (Z : Weights) (c : ℕ) : List ℕ :=
  (I.2.2.map Prod.fst).filter fun i => decide (lookupW Z (paidTag i) = c)

@[fun_prop] theorem quarterWeights_polytime :
    ComputableInPolyTime (fun x : Input × Weights => quarterWeights x.1 x.2)
      (encProd encInput encWeights) encWeights := by
  unfold quarterWeights
  fun_prop

@[fun_prop] theorem levelKeys_polytime :
    ComputableInPolyTime (fun x : (Input × Weights) × ℕ => levelKeys x.1.1 x.1.2 x.2)
      (encProd (encProd encInput encWeights) encNat) encNames := by
  unfold levelKeys
  fun_prop

private theorem lookupW_of_unique {W : Weights} {i c : ℕ}
    (hm : (i,c) ∈ W) (hu : ∀ d, (i,d) ∈ W → d = c) : lookupW W i = c := by
  let L := (W.filter fun r => decide (r.1 = i)).map Prod.snd
  have hc : c ∈ L := List.mem_map.mpr ⟨(i,c),List.mem_filter.mpr ⟨hm,decide_eq_true rfl⟩,rfl⟩
  have ha (d : ℕ) (hd : d ∈ L) : d = c := by
    obtain ⟨⟨j,v⟩,hv,rfl⟩ := List.mem_map.mp hd
    obtain ⟨hv,he⟩ := List.mem_filter.mp hv
    have hj : j = i := of_decide_eq_true he
    exact hu _ (hj ▸ hv)
  change L.headD 0 = c
  generalize L = xs at *
  cases xs with
  | nil => contradiction
  | cons _ _ => exact ha _ List.mem_cons_self

variable (I : Input) (W : Weights)

@[simp] theorem lookupW_quarterWeights_free (f : Entry I.2.1) :
    lookupW (quarterWeights I W) (freeTag f.val.1) = 4 := by
  apply lookupW_of_unique
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨f.val,f.property,rfl⟩)
  intro d hd
  rcases List.mem_append.mp hd with hd | hd
  · obtain ⟨g,_,hg⟩ := List.mem_map.mp hd
    exact (Prod.mk.inj hg).2.symm
  · obtain ⟨e,_,he⟩ := List.mem_map.mp hd
    exact (paidTag_ne_freeTag _ _ (Prod.mk.inj he).1).elim

@[simp] theorem lookupW_quarterWeights_paid (e : Entry I.2.2) :
    lookupW (quarterWeights I W) (paidTag e.val.1) = lookupW W e.val.1 := by
  apply lookupW_of_unique
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨e.val,e.property,rfl⟩)
  intro d hd
  rcases List.mem_append.mp hd with hd | hd
  · obtain ⟨f,_,hf⟩ := List.mem_map.mp hd
    exact (freeTag_ne_paidTag _ _ (Prod.mk.inj hf).1).elim
  · obtain ⟨r,_,hr⟩ := List.mem_map.mp hd
    obtain ⟨hk,hv⟩ := Prod.mk.inj hr
    exact hv.symm.trans (congrArg (lookupW W) (paidTag_injective hk))

/-- The combined weights decode to the scale-four capacities on all labels. -/
theorem lookupW_quarterWeights (h : Valid I) (x : Entry I.2.2 → ℝ)
    (hw : ∀ e : Entry I.2.2, lookupW W e.val.1 = Quarter.weight (F := Entry I.2.1) x (.inr e))
    (i : Entry I.2.1 ⊕ Entry I.2.2) :
    lookupW (quarterWeights I W) (combinedEquiv I h i).val.1 = Quarter.weight x i := by
  cases i with
  | inl f => rw [combined_key_free,lookupW_quarterWeights_free,Quarter.weight_free]
  | inr e => rw [combined_key_paid,lookupW_quarterWeights_paid,hw]

variable (Z : Weights) (c : ℕ)

theorem levelKeys_sublist : (levelKeys I Z c).Sublist (I.2.2.map Prod.fst) :=
  List.filter_sublist

@[simp] theorem mem_levelKeys (e : Entry I.2.2) :
    e ∈ selection I.2.2 (levelKeys I Z c) ↔ lookupW Z (paidTag e.val.1) = c := by
  rw [mem_selection,levelKeys,List.mem_filter,decide_eq_true_eq,and_iff_right (key_mem e)]

end MAP.Backend
