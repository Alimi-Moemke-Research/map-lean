/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WeightTable
public import MovePairs
public import RepairAll
public import HalfState
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Updating binary capacities by key

A state records the keys to round down and those to round up. We read
every row in table order, so all occurrences of a repeated key get the
same capacity even on malformed inputs.
-/

@[expose] public section
namespace MAP.Backend.WCut

open Cslib.Complexity Turing.MultiTapeTM

def value (W : Weights) (s : HalfState) (i : ℕ) : ℕ :=
  if i ∈ s.1 then lookupW W i - 1
  else if i ∈ s.2 then lookupW W i + 1
  else lookupW W i

def updated (t : Table) (W : Weights) (s : HalfState) : Weights :=
  t.map fun e => (e.1,value W s e.1)

def oddKeys (t : Table) (W : Weights) (s : HalfState) : List ℕ :=
  ((updated t W s).filter fun z => z.2.testBit 0).map Prod.fst

variable (t : Table) (W : Weights) (s : HalfState)

theorem lookupW_updated_of_mem {i : ℕ} (hi : i ∈ t.map Prod.fst) :
    lookupW (updated t W s) i = value W s i := by
  induction t with
  | nil => simp at hi
  | cons e t ih =>
    by_cases h : e.1 = i
    · simp [lookupW,updated,h]
    · have ht : i ∈ t.map Prod.fst := (List.mem_cons.mp hi).resolve_left (Ne.symm h)
      simpa only [lookupW,updated,List.map_cons,List.filter_cons,h,decide_false,
        Bool.false_eq_true,ite_false] using ih ht

@[simp] theorem lookupW_updated (e : Entry t) :
    lookupW (updated t W s) e.val.1 = value W s e.val.1 :=
  lookupW_updated_of_mem t W s (key_mem e)

theorem oddKeys_sublist : (oddKeys t W s).Sublist (t.map Prod.fst) := by
  have h : (oddKeys t W s).Sublist ((updated t W s).map Prod.fst) :=
    List.filter_sublist.map _
  simpa only [updated,List.map_map,Function.comp_def] using h

theorem oddKeys_subset : oddKeys t W s ⊆ t.map Prod.fst :=
  (oddKeys_sublist t W s).subset

theorem mem_oddKeys_iff (i : ℕ) :
    i ∈ oddKeys t W s ↔ i ∈ t.map Prod.fst ∧ value W s i % 2 = 1 := by
  simp only [oddKeys,updated,List.mem_map,List.mem_filter,Nat.testBit_zero,decide_eq_true_eq]
  constructor
  · rintro ⟨_,⟨⟨e,he,rfl⟩,hp⟩,rfl⟩
    exact ⟨⟨e,he,rfl⟩,hp⟩
  · rintro ⟨⟨e,he,rfl⟩,hp⟩
    exact ⟨_,⟨⟨e,he,rfl⟩,hp⟩,rfl⟩

theorem mem_oddKeys (e : Entry t) :
    e.val.1 ∈ oddKeys t W s ↔ value W s e.val.1 % 2 = 1 := by
  rw [mem_oddKeys_iff,and_iff_right (key_mem e)]

@[fun_prop] theorem value_polytime :
    ComputableInPolyTime (fun x : (Weights × HalfState) × ℕ => value x.1.1 x.1.2 x.2)
      (encProd (encProd encWeights encHalfState) encNat) encNat := by
  unfold value
  fun_prop

@[fun_prop] theorem updated_polytime :
    ComputableInPolyTime (fun x : (Table × Weights) × HalfState => updated x.1.1 x.1.2 x.2)
      (encProd (encProd encTable encWeights) encHalfState) encWeights := by
  let enc := encProd (encProd encTable encWeights) encHalfState
  have hp := ComputableInPolyTime.fst enc encRow
  have hr := ComputableInPolyTime.snd enc encRow
  have hi := ComputableInPolyTime.id' (encIn := enc)
  exact ComputableInPolyTime.mapWithInput
    (f := fun x e => (e.1,value x.1.2 x.2 e.1)) hi.fst'.fst'
    (hr.fst'.prod (value_polytime.comp ((hp.fst'.snd'.prod hp.snd').prod hr.fst')))

@[fun_prop] theorem oddKeys_polytime :
    ComputableInPolyTime (fun x : (Table × Weights) × HalfState => oddKeys x.1.1 x.1.2 x.2)
      (encProd (encProd encTable encWeights) encHalfState) encNames := by
  unfold oddKeys
  fun_prop

end MAP.Backend.WCut
