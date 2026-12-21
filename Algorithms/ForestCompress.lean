/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Input
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Suppressing free path interiors on encoded inputs

Keep the vertices of free degree at most one. Name a nontrivial free path
by its smaller endpoint, using that name as the key of the compressed row.
The paid table retains its original keys and order. The reduction and its
running time bound are defined on every input, regardless of the free graph.
-/

@[expose] public section
namespace MAP.Backend

open Finset Cslib.Multigraph Cslib.Complexity Turing.MultiTapeTM

variable (I : Input)

/-- The graph used for free component queries. -/
abbrev freeInput : Cslib.Complexity.Graph := ⟨I.1,I.2.1.map Prod.snd⟩

/-- Count labels individually, including parallel free rows. -/
def freeCount (v : ℕ) : ℕ :=
  (I.2.1.filter fun f => decide (v = f.2.1 ∨ v = f.2.2)).length

def terminalNames : List ℕ :=
  I.1.dedup.filter fun v => decide (freeCount I v ≤ 1)

/-- Larger terminals in the same component of the original free graph. -/
def upperNames (v : ℕ) : List ℕ :=
  (terminalNames I).filter fun w =>
    decide (v < w) && decide (w ∈ componentFrom (freeInput I) I.1 v)

def upperMate (v : ℕ) : ℕ := (upperNames I v).headD v

/-- Only the lesser end of each nontrivial path creates a row. -/
def pathStarts : List ℕ :=
  (terminalNames I).filter fun v => decide (v < upperMate I v)

def pathRows : Table :=
  (pathStarts I).map fun v => (v,v,upperMate I v)

def terminalLinks : Table :=
  I.2.2.filter fun e => decide (e.2.1 ∈ terminalNames I ∧ e.2.2 ∈ terminalNames I)

/-- Replace each free path by one edge, leaving singleton components intact. -/
def compress : Input := (terminalNames I,pathRows I,terminalLinks I)

section Time

@[fun_prop] theorem freeInput_polytime :
    ComputableInPolyTime freeInput encInput encGraph := by
  unfold freeInput
  fun_prop

@[fun_prop] theorem freeCount_polytime :
    ComputableInPolyTime (fun x : Input × ℕ => freeCount x.1 x.2)
      (encProd encInput encNat) encUnary := by
  unfold freeCount
  fun_prop

@[fun_prop] theorem terminalNames_polytime :
    ComputableInPolyTime terminalNames encInput encNames := by
  unfold terminalNames
  fun_prop

@[fun_prop] theorem freeComponent_polytime :
    ComputableInPolyTime (fun x : Input × ℕ => componentFrom (freeInput x.1) x.1.1 x.2)
      (encProd encInput encNat) encNames := by
  have hp := ComputableInPolyTime.fst encInput encNat
  exact componentFrom_polytime.comp
    (((freeInput_polytime.comp hp).prod hp.fst').prod (ComputableInPolyTime.snd encInput encNat))

@[fun_prop] theorem upperNames_polytime :
    ComputableInPolyTime (fun x : Input × ℕ => upperNames x.1 x.2)
      (encProd encInput encNat) encNames := by
  have hp := ComputableInPolyTime.fst (encProd encInput encNat) encNat
  have hw := ComputableInPolyTime.snd (encProd encInput encNat) encNat
  have lt := ComputableInPolyTime.binary_lt' hp.snd' hw
  have hm := ComputableInPolyTime.decide_mem (freeComponent_polytime.comp hp) hw
  exact ComputableInPolyTime.filterWith (ComputableInPolyTime.bool_and' lt hm)
    ComputableInPolyTime.id' (terminalNames_polytime.comp (ComputableInPolyTime.fst encInput encNat))

@[fun_prop] theorem upperMate_polytime :
    ComputableInPolyTime (fun x : Input × ℕ => upperMate x.1 x.2)
      (encProd encInput encNat) encNat := by
  unfold upperMate
  fun_prop

@[fun_prop] theorem pathStarts_polytime :
    ComputableInPolyTime pathStarts encInput encNames := by
  unfold pathStarts
  fun_prop

@[fun_prop] theorem pathRows_polytime : ComputableInPolyTime pathRows encInput encTable := by
  unfold pathRows
  fun_prop

@[fun_prop] theorem terminalLinks_polytime :
    ComputableInPolyTime terminalLinks encInput encTable := by
  unfold terminalLinks
  fun_prop

@[fun_prop] theorem compress_polytime : ComputableInPolyTime compress encInput encInput := by
  unfold compress
  fun_prop

end Time

theorem mem_terminalNames {v : ℕ} :
    v ∈ terminalNames I ↔ v ∈ I.1 ∧ freeCount I v ≤ 1 := by
  simp [terminalNames]

theorem mem_upperNames {v w : ℕ} :
    w ∈ upperNames I v ↔ w ∈ terminalNames I ∧ v < w ∧
      w ∈ componentFrom (freeInput I) I.1 v := by
  simp [upperNames]

theorem mem_pathStarts {v : ℕ} :
    v ∈ pathStarts I ↔ v ∈ terminalNames I ∧ v < upperMate I v := by
  simp [pathStarts]

theorem upperMate_mem {v : ℕ} (h : v < upperMate I v) : upperMate I v ∈ upperNames I v := by
  unfold upperMate at h ⊢
  cases he : upperNames I v with
  | nil => simp [he] at h
  | cons _ _ => exact List.mem_cons_self ..

theorem terminalLinks_sublist : (terminalLinks I).Sublist I.2.2 := List.filter_sublist

/-- Each compressed table has unique keys and valid distinct endpoints. -/
theorem compress_valid (h : Valid I) : Valid (compress I) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · have hn : (pathStarts I).Nodup := ((List.nodup_dedup _).filter _).filter _
    simpa [compress,pathRows,Function.comp_def] using hn
  · intro f hf
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (show f ∈ pathRows I from hf)
    obtain ⟨hv,hl⟩ := (mem_pathStarts I).mp hv
    exact ⟨hv,((mem_upperNames I).mp (upperMate_mem I hl)).1,hl.ne⟩
  · exact h.2.1.sublist ((terminalLinks_sublist I).map _)
  · intro e he
    obtain ⟨he,hv⟩ := List.mem_filter.mp (show e ∈ terminalLinks I from he)
    exact ⟨(of_decide_eq_true hv).1,(of_decide_eq_true hv).2,(h.2.2 _ he).2.2⟩

/-- Inclusion of the compressed vertex names into the original instance. -/
def vertexLift : Vtx (compress I) ↪ Vtx I where
  toFun v := ⟨v.val,((mem_terminalNames I).mp v.property).1⟩
  inj' _ _ h := Subtype.ext (congrArg (fun v : Vtx I => v.val) h)

/-- Each compressed paid label is the original row with the same key. -/
def paidLift : Entry (compress I).2.2 ↪ Entry I.2.2 where
  toFun e := ⟨e.val,(terminalLinks_sublist I).subset e.property⟩
  inj' _ _ h := Subtype.ext (congrArg (fun e : Entry I.2.2 => e.val) h)

@[simp] theorem vertexLift_val (v : Vtx (compress I)) :
    (vertexLift I v).val = v.val := rfl

@[simp] theorem paidLift_val (e : Entry (compress I).2.2) :
    (paidLift I e).val = e.val := rfl

theorem paidLift_map (h : Valid I) (e : Entry (compress I).2.2) :
    ((network (compress I) (compress_valid I h)).paid e).map (vertexLift I) =
      (network I h).paid (paidLift I e) := rfl


theorem compressed_keys_subset :
    ((compress I).2.2.map Prod.fst) ⊆ (I.2.2.map Prod.fst) :=
  ((terminalLinks_sublist I).map _).subset

/-- A list of keys returned on the compressed instance selects exactly
the lifted labels when read on the original instance. -/
theorem compressed_selection (h : Valid I) (xs : List ℕ)
    (hx : ∀ i ∈ xs, i ∈ (compress I).2.2.map Prod.fst) :
    (selection (compress I).2.2 xs).map (paidLift I) = selection I.2.2 xs := by
  ext e
  rw [mem_map,mem_selection]
  constructor
  · rintro ⟨d,hd,rfl⟩
    exact (mem_selection (compress I).2.2 xs).mp hd
  · intro he
    obtain ⟨d,hd⟩ := mem_keys_iff.mp (hx _ he)
    exact ⟨d,(mem_selection _ _).mpr (hd.symm ▸ he),key_injective h.2 hd⟩

end MAP.Backend
