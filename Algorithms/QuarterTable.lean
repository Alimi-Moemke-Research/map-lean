/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Input
public import MAP.Half
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Combining the free and paid label tables

Tag each free key with a zero bit and each paid key with a one bit.
This preserves the endpoints and distinguishes labels even when the
original tables use the same keys or contain parallel edges.
-/

@[expose] public section
namespace MAP.Backend

open Cslib.Complexity Turing.MultiTapeTM

def freeTag (i : ℕ) := i + i
def paidTag (i : ℕ) := i + i + 1

theorem freeTag_injective : Function.Injective freeTag := by
  intro i j h
  unfold freeTag at h
  omega

theorem paidTag_injective : Function.Injective paidTag := by
  intro i j h
  unfold paidTag at h
  omega

@[simp] theorem freeTag_inj {i j : ℕ} : freeTag i = freeTag j ↔ i = j :=
  freeTag_injective.eq_iff

@[simp] theorem paidTag_inj {i j : ℕ} : paidTag i = paidTag j ↔ i = j :=
  paidTag_injective.eq_iff

@[simp] theorem freeTag_ne_paidTag (i j : ℕ) : freeTag i ≠ paidTag j := by
  unfold freeTag paidTag
  omega

@[simp] theorem paidTag_ne_freeTag (i j : ℕ) : paidTag i ≠ freeTag j :=
  (freeTag_ne_paidTag j i).symm

variable (I : Input)

/-- Record all labels in one table while retaining the two namespaces. -/
def combinedTable : Table :=
  I.2.1.map (fun f => (freeTag f.1,f.2)) ++ I.2.2.map (fun e => (paidTag e.1,e.2))

theorem combined_keys :
    (combinedTable I).map Prod.fst =
      (I.2.1.map Prod.fst).map freeTag ++ (I.2.2.map Prod.fst).map paidTag := by
  simp only [combinedTable,List.map_append,List.map_map,Function.comp_def]

theorem combined_valid (h : Valid I) : ValidTable I.1 (combinedTable I) := by
  constructor
  · rw [combined_keys,List.nodup_append]
    refine ⟨h.1.1.map freeTag_injective,h.2.1.map paidTag_injective,?_⟩
    intro i hi j hj
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hi
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hj
    exact freeTag_ne_paidTag u v
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hr
      exact h.1.2 f hf
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
      exact h.2.2 e he

/-- Inject a free or paid row into the combined table. -/
def tagEntry : Entry I.2.1 ⊕ Entry I.2.2 → Entry (combinedTable I)
  | .inl f => ⟨(freeTag f.val.1,f.val.2),List.mem_append_left _
      (List.mem_map.mpr ⟨_,f.property,rfl⟩)⟩
  | .inr e => ⟨(paidTag e.val.1,e.val.2),List.mem_append_right _
      (List.mem_map.mpr ⟨_,e.property,rfl⟩)⟩

theorem untag_mem (e : Entry (combinedTable I)) :
    (e.val.1 % 2 = 0 → (e.val.1 / 2,e.val.2) ∈ I.2.1) ∧
    (e.val.1 % 2 ≠ 0 → (e.val.1 / 2,e.val.2) ∈ I.2.2) := by
  obtain ⟨r,hr⟩ := e
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hr
    have hm : freeTag f.1 % 2 = 0 := by unfold freeTag; omega
    have hd : freeTag f.1 / 2 = f.1 := by unfold freeTag; omega
    simp [hm,hd,hf]
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
    have hm : paidTag e.1 % 2 ≠ 0 := by unfold paidTag; omega
    have hd : paidTag e.1 / 2 = e.1 := by unfold paidTag; omega
    simp [hm,hd,he]

/-- Recover the original row by reading the low bit and halving the key. -/
def untagEntry (e : Entry (combinedTable I)) : Entry I.2.1 ⊕ Entry I.2.2 :=
  if hp : e.val.1 % 2 = 0 then .inl ⟨(e.val.1 / 2,e.val.2),(untag_mem I e).1 hp⟩
  else .inr ⟨(e.val.1 / 2,e.val.2),(untag_mem I e).2 hp⟩

variable (h : Valid I)

/-- A tagged row encodes exactly one label in the original network. -/
def combinedEquiv : Entry I.2.1 ⊕ Entry I.2.2 ≃ Entry (combinedTable I) where
  toFun := tagEntry I
  invFun := untagEntry I
  left_inv := by
    rintro (f | e)
    · have hp : (tagEntry I (.inl f)).val.1 % 2 = 0 := by
        simp only [tagEntry,freeTag]
        omega
      rw [untagEntry,dite_eq_left hp]
      apply congrArg Sum.inl
      apply key_injective h.1
      simp only [tagEntry,freeTag]
      omega
    · have hp : (tagEntry I (.inr e)).val.1 % 2 ≠ 0 := by
        simp only [tagEntry,paidTag]
        omega
      rw [untagEntry,dite_eq_right hp]
      apply congrArg Sum.inr
      apply key_injective h.2
      simp only [tagEntry,paidTag]
      omega
  right_inv := by
    intro e
    apply key_injective (combined_valid I h)
    unfold untagEntry
    split <;> simp only [tagEntry,freeTag,paidTag] <;> omega

@[simp] theorem combined_key_free (f : Entry I.2.1) :
    (combinedEquiv I h (.inl f)).val.1 = freeTag f.val.1 := rfl

@[simp] theorem combined_key_paid (e : Entry I.2.2) :
    (combinedEquiv I h (.inr e)).val.1 = paidTag e.val.1 := rfl

@[simp] theorem combined_endpoints (e : Entry I.2.1 ⊕ Entry I.2.2) :
    endpoints (combined_valid I h) (combinedEquiv I h e) = Half.ends (network I h) e := by
  cases e <;> rfl

@[fun_prop] theorem freeTag_polytime : ComputableInPolyTime freeTag encNat encNat := by
  unfold freeTag
  fun_prop

@[fun_prop] theorem paidTag_polytime : ComputableInPolyTime paidTag encNat encNat := by
  unfold paidTag
  fun_prop

@[fun_prop] theorem combinedTable_polytime :
    ComputableInPolyTime combinedTable encInput encTable := by
  unfold combinedTable
  fun_prop

end MAP.Backend
