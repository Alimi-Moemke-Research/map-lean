/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ReserveGraph
public import QuarterTable
public import FaceDecode
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Labelled copies for the two sparse residual problems

The first step reserves three copies of each fixed edge and gives each
paid label one optional copy. The second reserves two copies of each
fixed edge and offers two optional copies. Medium labels contribute
one mandatory copy in either case. The low bit of each optional key
records which copy it identifies.
-/

@[expose] public section
namespace MAP.Backend.Thin

open Finset Cslib.Multigraph Turing.MultiTapeTM

def a (dbl : Bool) : ℕ := if dbl then 2 else 3
def d (dbl : Bool) : ℕ := if dbl then 2 else 1

variable (I : Input) (h : Valid I) (T M : List ℕ) (dbl : Bool)

def fixedPairs (I : Input) (T : List ℕ) : List (ℕ × ℕ) :=
  I.2.1.map Prod.snd ++ ((I.2.2.filter fun e => decide (e.1 ∈ T)).map Prod.snd)

def requiredPairs (I : Input) (T M : List ℕ) (dbl : Bool) : List (ℕ × ℕ) :=
  let L := fixedPairs I T
  L ++ L ++ (if dbl then [] else L) ++
    ((I.2.2.filter fun e => decide (e.1 ∈ M)).map Prod.snd)

def mandatory (I : Input) (T M : List ℕ) (dbl : Bool) : Table :=
  let L := requiredPairs I T M dbl
  (List.range L.length).zip L

def optional (I : Input) (dbl : Bool) : Table :=
  I.2.2.map (fun e => (freeTag e.1,e.2)) ++
    if dbl then I.2.2.map (fun e => (paidTag e.1,e.2)) else []

def aux (I : Input) (T M : List ℕ) (dbl : Bool) : Input :=
  (I.1,mandatory I T M dbl,optional I dbl)

def dup (dbl : Bool) (p : Face.Point) : Face.Point :=
  (p.1 ++ (if dbl then p.1 else []),p.2)

def back (I : Input) (dbl : Bool) (ys : List ℕ) : List ℕ :=
  (I.2.2.filter fun e => decide (freeTag e.1 ∈ ys ∨ (dbl = true ∧ paidTag e.1 ∈ ys))).map Prod.fst

theorem optional_length : (optional I dbl).length = d dbl * I.2.2.length := by
  cases dbl <;> simp [optional,d,two_mul]

theorem dup_length (p : Face.Point) (hp : p.1.length = I.2.2.length) :
    (dup dbl p).1.length = (optional I dbl).length := by
  cases dbl <;> simp [optional,dup,hp]

include h in
theorem optional_valid : ValidTable I.1 (optional I dbl) := by
  cases dbl with
  | false =>
    simp only [optional,Bool.false_eq_true,ite_false,List.append_nil]
    refine ⟨?_,?_⟩
    · simpa only [List.map_map,Function.comp_def] using h.2.1.map freeTag_injective
    · intro r hr
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
      exact h.2.2 e he
  | true => exact combined_valid (I.1,I.2.2,I.2.2) ⟨h.2,h.2⟩

include h in
theorem aux_valid : Valid (aux I T M dbl) := by
  refine ⟨⟨?_,?_⟩,optional_valid I h dbl⟩
  · dsimp only [aux,mandatory]
    rw [List.map_fst_zip (by simp)]
    exact List.nodup_range
  · rintro ⟨i,e⟩ he
    have hm : e ∈ requiredPairs I T M dbl := (List.of_mem_zip he).2
    have good {t : Table} (ht : ValidTable I.1 t) (ha : e ∈ t.map Prod.snd) :
        e.1 ∈ I.1 ∧ e.2 ∈ I.1 ∧ e.1 ≠ e.2 := by
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
      exact ht.2 _ hr
    have paid {q : Row → Bool} (ha : e ∈ (I.2.2.filter q).map Prod.snd) :
        e.1 ∈ I.1 ∧ e.2 ∈ I.1 ∧ e.1 ≠ e.2 :=
      good h.2 ((List.filter_sublist.map Prod.snd).subset ha)
    have fixed (ha : e ∈ fixedPairs I T) : e.1 ∈ I.1 ∧ e.2 ∈ I.1 ∧ e.1 ≠ e.2 :=
      (List.mem_append.mp ha).elim (good h.1) paid
    rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_append.mp hm with hm | hm
      · exact (List.mem_append.mp hm).elim fixed fixed
      · split at hm
        · contradiction
        exact fixed hm
    exact paid hm

private theorem rawCap_append {vs : List ℕ} (a b : List (ℕ × ℕ))
    (S : Finset {v // v ∈ vs}) :
    rawCap vs (a ++ b) S = rawCap vs a S + rawCap vs b S :=
  List.countP_append ..

theorem aux_free_cut (S : Finset (Vtx I)) :
    (edgeCut (network (aux I T M dbl) (aux_valid I h T M dbl)).free S).card =
      a dbl * ((edgeCut (network I h).free S).card +
        (edgeCut (network I h).paid S ∩ selection I.2.2 T).card) +
        (edgeCut (network I h).paid S ∩ selection I.2.2 M).card := by
  refine (rawCap_rows (aux_valid I h T M dbl).1 S).symm.trans ?_
  have he : (mandatory I T M dbl).map Prod.snd = requiredPairs I T M dbl :=
    List.map_snd_zip (by simp)
  change rawCap I.1 ((mandatory I T M dbl).map Prod.snd) S = _
  rw [he]
  cases dbl <;> simp only [requiredPairs,Bool.false_eq_true,ite_true,ite_false,List.append_nil,
    fixedPairs,rawCap_append,rawCap_rows h.1,rawCap_selected h.2,network,a] <;> omega

/-- Drop the tag while retaining the two endpoints. -/
def original (e : Entry (optional I dbl)) : Entry I.2.2 :=
  ⟨(e.val.1 / 2,e.val.2),by
    obtain ⟨r,hr⟩ := e
    dsimp only
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
      have hh : freeTag u.1 / 2 = u.1 := by unfold freeTag; omega
      simpa only [hh] using hu
    · split at hr
      · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
        have hh : paidTag u.1 / 2 = u.1 := by unfold paidTag; omega
        simpa only [hh] using hu
      contradiction⟩

theorem aux_paid (e : Entry (optional I dbl)) :
    (network (aux I T M dbl) (aux_valid I h T M dbl)).paid e =
      (network I h).paid (original I dbl e) := rfl

abbrev CopiesInput := Input × List ℕ × List ℕ × Bool
abbrev encCopiesInput := encProd encInput (encProd encNames (encProd encNames encBool))

@[fun_prop] theorem requiredPairs_polytime :
    ComputableInPolyTime (fun x : CopiesInput => requiredPairs x.1 x.2.1 x.2.2.1 x.2.2.2)
      encCopiesInput (encList (encProd encNat encNat)) := by
  unfold requiredPairs fixedPairs
  dsimp only
  fun_prop

@[fun_prop] theorem optional_polytime :
    ComputableInPolyTime (fun x : Input × Bool => optional x.1 x.2)
      (encProd encInput encBool) encTable := by
  unfold optional
  fun_prop

@[fun_prop] theorem aux_polytime :
    ComputableInPolyTime (fun x : CopiesInput => aux x.1 x.2.1 x.2.2.1 x.2.2.2)
      encCopiesInput encInput := by
  have hi := ComputableInPolyTime.fst encInput (encProd encNames (encProd encNames encBool))
  have hs := ComputableInPolyTime.snd encInput (encProd encNames (encProd encNames encBool))
  have he := requiredPairs_polytime
  have hl := (ComputableInPolyTime.length (encProd encNat encNat)).comp he
  have hn := ComputableInPolyTime.range_binary.comp hl
  have hm := (ComputableInPolyTime.zip encNat (encProd encNat encNat)).comp (hn.prod he)
  exact hi.fst'.prod (hm.prod (optional_polytime.comp (hi.prod hs.snd'.snd')))

@[fun_prop] theorem dup_polytime :
    ComputableInPolyTime (fun x : Bool × Face.Point => dup x.1 x.2)
      (encProd encBool Face.encPoint) Face.encPoint := by
  unfold dup
  fun_prop

@[fun_prop] theorem back_polytime :
    ComputableInPolyTime (fun x : Input × Bool × List ℕ => back x.1 x.2.1 x.2.2)
      (encProd encInput (encProd encBool encNames)) encNames := by
  unfold back
  fun_prop

end MAP.Backend.Thin
