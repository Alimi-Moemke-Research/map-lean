/- SPDX-License-Identifier: Apache-2.0 -/
module

public import EndpointBackend
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts

/-!
# Contracting whole blocks in labelled tables

The merged vertex receives the least declared name among the merged
vertices. Undeclared endpoints keep their names. Thus even on arbitrary
inputs every projected name has at most its original bit length. Removing
loops preserves the order and keys of the remaining rows.
-/

@[expose] public section
namespace MAP.Backend.Saving

open Finset Turing.MultiTapeTM

def leastName (xs : List ℕ) : ℕ :=
  (xs.filter fun v => xs.all fun u => decide (v ≤ u)).headD 0

def projectName (xs : List ℕ) (v : ℕ) : ℕ :=
  if v ∈ xs then leastName xs else v

def projectRow (xs : List ℕ) (e : Backend.Row) : Backend.Row :=
  (e.1,projectName xs e.2.1,projectName xs e.2.2)

def projectTable (xs : List ℕ) (t : Table) : Table :=
  (t.filter fun e => decide (projectName xs e.2.1 ≠ projectName xs e.2.2)).map (projectRow xs)

def keepNames (vs xs : List ℕ) : List ℕ :=
  vs.filter fun v => decide (v = leastName xs ∨ v ∉ xs)

def mergedNames (I : Input) (C : List ℕ) : List ℕ :=
  I.1.filter fun v => decide (blockName I v ∈ C)

def collapse (I : Input) (C : List ℕ) : Input :=
  let xs := mergedNames I C
  (keepNames I.1 xs,projectTable xs I.2.1,projectTable xs I.2.2)

@[fun_prop] theorem leastName_polytime : ComputableInPolyTime leastName encNames encNat := by
  unfold leastName
  fun_prop

@[fun_prop] theorem projectName_polytime :
    ComputableInPolyTime (fun x : List ℕ × ℕ => projectName x.1 x.2)
      (encProd encNames encNat) encNat := by
  unfold projectName
  fun_prop

@[fun_prop] theorem projectTable_polytime :
    ComputableInPolyTime (fun x : List ℕ × Table => projectTable x.1 x.2)
      (encProd encNames encTable) encTable := by
  unfold projectTable projectRow
  fun_prop

@[fun_prop] theorem mergedNames_polytime :
    ComputableInPolyTime (fun x : Input × List ℕ => mergedNames x.1 x.2)
      (encProd encInput encNames) encNames := by
  unfold mergedNames
  fun_prop

@[fun_prop] theorem collapse_polytime :
    ComputableInPolyTime (fun x : Input × List ℕ => collapse x.1 x.2)
      (encProd encInput encNames) encInput := by
  unfold collapse keepNames
  dsimp only
  fun_prop

variable {vs xs : List ℕ} {u : ℕ}

/-- The minimum can be found by comparing every pair of listed names. -/
theorem leastName_spec (hu : u ∈ xs) : leastName xs ∈ xs ∧ leastName xs ≤ u := by
  let ys := xs.filter fun v => xs.all fun w => decide (v ≤ w)
  have hy (v : ℕ) : v ∈ ys ↔ v ∈ xs ∧ ∀ w ∈ xs, v ≤ w := by
    simp [ys,List.all_eq_true]
  obtain ⟨v,hv,hm⟩ := Finset.exists_min_image xs.toFinset id ⟨u,List.mem_toFinset.mpr hu⟩
  have hv' : v ∈ ys :=
    (hy v).mpr ⟨List.mem_toFinset.mp hv,fun w hw => hm w (List.mem_toFinset.mpr hw)⟩
  have he : leastName xs = ys.headD 0 := rfl
  have hs : leastName xs ∈ ys := by
    rw [he]
    cases hy' : ys with
    | nil => exact (List.ne_nil_of_mem hv' hy').elim
    | cons => exact List.mem_cons_self
  exact ⟨((hy _).mp hs).1,((hy _).mp hs).2 _ hu⟩

theorem projectName_le (xs : List ℕ) (u : ℕ) : projectName xs u ≤ u := by
  unfold projectName
  split
  next h => exact (leastName_spec h).2
  exact le_rfl

@[simp] theorem mem_keepNames : u ∈ keepNames vs xs ↔ u ∈ vs ∧ (u = leastName xs ∨ u ∉ xs) := by
  simp [keepNames]

theorem projectName_mem (hx : xs ⊆ vs) (hu : u ∈ vs) : projectName xs u ∈ keepNames vs xs := by
  by_cases h : u ∈ xs
  · rw [projectName,ite_eq_left h]
    exact mem_keepNames.mpr ⟨hx (leastName_spec h).1,.inl rfl⟩
  rw [projectName,ite_eq_right h]
  exact mem_keepNames.mpr ⟨hu,.inr h⟩

theorem projectTable_keys (xs : List ℕ) (t : Table) :
    ((projectTable xs t).map Prod.fst).Sublist (t.map Prod.fst) := by
  rw [projectTable,List.map_map]
  exact List.filter_sublist.map Prod.fst

theorem projectTable_valid {t : Table} (ht : ValidTable vs t) (hx : xs ⊆ vs) :
    ValidTable (keepNames vs xs) (projectTable xs t) := by
  refine ⟨ht.1.sublist (projectTable_keys _ _),?_⟩
  intro e he
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
  obtain ⟨hm,hne⟩ := List.mem_filter.mp hr
  exact ⟨projectName_mem hx (ht.2 _ hm).1,projectName_mem hx (ht.2 _ hm).2.1,of_decide_eq_true hne⟩

theorem projectTable_length (xs : List ℕ) (t : Table) :
    (encTable (projectTable xs t)).length ≤ (encTable t).length := by
  refine (length_encList_map_le encRow encRow (f := projectRow xs) ?_).trans
    (length_encList_sublist encRow List.filter_sublist)
  intro e _
  have hx := length_encNat_mono (projectName_le xs e.2.1)
  have hy := length_encNat_mono (projectName_le xs e.2.2)
  simp only [encRow,length_encProd,projectRow]
  omega

variable (I : Input) (h : Valid I) (C : List ℕ)

include h in
theorem collapse_valid : Valid (collapse I C) :=
  ⟨projectTable_valid h.1 List.filter_sublist.subset,projectTable_valid h.2 List.filter_sublist.subset⟩

theorem collapse_vertices : (collapse I C).1.Sublist I.1 :=
  List.filter_sublist

theorem collapse_free_keys :
    ((collapse I C).2.1.map Prod.fst).Sublist (I.2.1.map Prod.fst) :=
  projectTable_keys _ _

theorem collapse_paid_keys :
    ((collapse I C).2.2.map Prod.fst).Sublist (I.2.2.map Prod.fst) :=
  projectTable_keys _ _

/-- This bound applies at every iteration, without any validity assumptions. -/
theorem collapse_length : (encInput (collapse I C)).length ≤ (encInput I).length := by
  have hv : (encNames (collapse I C).1).length ≤ (encNames I.1).length :=
    length_encList_sublist encNat (collapse_vertices I C)
  have hf : (encTable (collapse I C).2.1).length ≤ (encTable I.2.1).length :=
    projectTable_length _ _
  have he : (encTable (collapse I C).2.2).length ≤ (encTable I.2.2).length :=
    projectTable_length _ _
  simp only [encInput,length_encProd]
  omega

end MAP.Backend.Saving
