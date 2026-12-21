/- SPDX-License-Identifier: Apache-2.0 -/
module

public import SparseInput
public import MAP.LaminarCover
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership

/-!
# Choosing a label in a laminar cover

Pick a minimal remaining shore. Then scan its boundary for a label that
hits every ancestor whose boundary meets this one. The tests use the
declared vertices and paid rows so they tolerate repeated vertex names
and multiple representations of the same shore.
-/

@[expose] public section
namespace MAP.Backend.Thin

open Finset MAP.Laminar Cslib.Multigraph Turing.MultiTapeTM

def coverBoundary (I : Input) (h : Valid I) (M : List ℕ) (S : Finset (Vtx I)) :
    Finset (Entry I.2.2) :=
  edgeCut (network I h).paid S ∩ selection I.2.2 M

namespace Pick

abbrev Rows := List (List ℕ)
abbrev encRows := encList encNames
abbrev Data := (Input × List ℕ) × Rows
abbrev encData := encProd (encProd encInput encNames) encRows

def contained (I : Input) (a b : List ℕ) : Bool :=
  I.1.all fun v => decide (v ∉ a ∨ v ∈ b)

def leaf (I : Input) (rows : Rows) : List ℕ :=
  (rows.filter fun a => rows.all fun b => !contained I b a || contained I a b).headD []

def hits (M a : List ℕ) (e : Row) : Bool :=
  crosses a e && decide (e.1 ∈ M)

def shared (I : Input) (M a b : List ℕ) : Bool :=
  I.2.2.any fun e => hits M a e && hits M b e

def far (I : Input) (M : List ℕ) (rows : Rows) (a : List ℕ) (e : Row) : Bool :=
  hits M a e && rows.all fun b => !(contained I a b && shared I M a b) || hits M b e

def pick (I : Input) (M : List ℕ) (rows : Rows) : Row :=
  (I.2.2.filter (far I M rows (leaf I rows))).headD (0,0,0)

section Time

@[fun_prop] theorem contained_polytime :
    ComputableInPolyTime (fun x : (Input × List ℕ) × List ℕ => contained x.1.1 x.1.2 x.2)
      (encProd (encProd encInput encNames) encNames) encBool := by
  unfold contained
  fun_prop

@[fun_prop] theorem leaf_polytime :
    ComputableInPolyTime (fun x : Input × Rows => leaf x.1 x.2)
      (encProd encInput encRows) encNames := by
  let d := encProd encInput encRows
  have hr := ComputableInPolyTime.snd encInput encRows
  have ha := ComputableInPolyTime.fst (encProd d encNames) encNames
  have hb := ComputableInPolyTime.snd (encProd d encNames) encNames
  have hi := ha.fst'.fst'
  have hu := contained_polytime.comp ((hi.prod hb).prod ha.snd')
  have hv := contained_polytime.comp ((hi.prod ha.snd').prod hb)
  have ht := ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_not.comp hu) hv
  have hall := ComputableInPolyTime.allWith ht ComputableInPolyTime.id'
    (ComputableInPolyTime.fst d encNames).snd'
  exact (ComputableInPolyTime.headD (encA := encNames) []).comp
    (ComputableInPolyTime.filterWith hall ComputableInPolyTime.id' hr)

@[fun_prop] theorem hits_polytime :
    ComputableInPolyTime (fun x : (List ℕ × List ℕ) × Row => hits x.1.1 x.1.2 x.2)
      (encProd (encProd encNames encNames) encRow) encBool := by
  unfold hits
  fun_prop

@[fun_prop] theorem shared_polytime :
    ComputableInPolyTime (fun x : ((Input × List ℕ) × List ℕ) × List ℕ =>
      shared x.1.1.1 x.1.1.2 x.1.2 x.2)
      (encProd (encProd (encProd encInput encNames) encNames) encNames) encBool := by
  let d := encProd (encProd (encProd encInput encNames) encNames) encNames
  have hp := ComputableInPolyTime.fst d encRow
  have he := ComputableInPolyTime.snd d encRow
  have hm := hp.fst'.fst'.snd'
  have ht := ComputableInPolyTime.bool_and'
    (hits_polytime.comp ((hm.prod hp.fst'.snd').prod he))
    (hits_polytime.comp ((hm.prod hp.snd').prod he))
  exact ComputableInPolyTime.anyWith ht ComputableInPolyTime.id'
    (ComputableInPolyTime.id' (encIn := d)).fst'.fst'.fst'.snd'.snd'

@[fun_prop] theorem far_polytime :
    ComputableInPolyTime (fun x : (Data × List ℕ) × Row =>
      far x.1.1.1.1 x.1.1.1.2 x.1.1.2 x.1.2 x.2)
      (encProd (encProd encData encNames) encRow) encBool := by
  let d := encProd (encProd encData encNames) encRow
  have hx := ComputableInPolyTime.id' (encIn := d)
  have hp := ComputableInPolyTime.fst d encNames
  have hb := ComputableInPolyTime.snd d encNames
  have hi := hp.fst'.fst'.fst'
  have ha := hp.fst'.snd'
  have hu := contained_polytime.comp ((hi.fst'.prod ha).prod hb)
  have hv := shared_polytime.comp ((hi.prod ha).prod hb)
  have hw := hits_polytime.comp ((hi.snd'.prod hb).prod hp.snd')
  have ht := ComputableInPolyTime.bool_or'
    (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.bool_and' hu hv)) hw
  exact ComputableInPolyTime.bool_and'
    (hits_polytime.comp ((hx.fst'.fst'.fst'.snd'.prod hx.fst'.snd').prod hx.snd'))
    (ComputableInPolyTime.allWith ht hx hx.fst'.fst'.snd')

@[fun_prop] theorem pick_polytime :
    ComputableInPolyTime (fun x : Data => pick x.1.1 x.1.2 x.2) encData encRow := by
  have hd := ComputableInPolyTime.id' (encIn := encData)
  have hl := leaf_polytime.comp (hd.fst'.fst'.prod hd.snd')
  exact (ComputableInPolyTime.headD (encA := encRow) (0,0,0)).comp
    (ComputableInPolyTime.filterWith far_polytime (hd.prod hl) hd.fst'.fst'.snd'.snd')

end Time

private theorem imp_test (x y : Bool) :
    (!x || y) = true ↔ (x = true → y = true) := by
  cases x <;> cases y <;> decide

private theorem first_mem {α : Type} (l : List α) (d : α) {v : α} (hv : v ∈ l) :
    l.headD d ∈ l := by
  cases l with
  | nil => contradiction
  | cons => exact List.mem_cons_self

variable (I : Input) (h : Valid I) (M : List ℕ) (rows : Rows)

theorem contained_spec (a b : List ℕ) :
    contained I a b = true ↔ shore I a ⊆ shore I b := by
  simp only [contained,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro h v hv
    exact (mem_shore ..).mpr ((h v.val v.property).resolve_left (not_not.mpr ((mem_shore ..).mp hv)))
  · intro hs v hv
    by_cases ha : v ∈ a
    · exact .inr ((mem_shore I b (v := ⟨v,hv⟩)).mp (hs ((mem_shore I a).mpr ha)))
    exact .inl ha

theorem leaf_spec (hl : (shores I rows).Nonempty) :
    shore I (leaf I rows) ∈ shores I rows ∧
    ∀ S ∈ shores I rows, S ⊆ shore I (leaf I rows) → shore I (leaf I rows) ⊆ S := by
  let R := rows.filter fun a => rows.all fun b => !contained I b a || contained I a b
  have hr (a : List ℕ) :
      a ∈ R ↔ a ∈ rows ∧ ∀ b ∈ rows, shore I b ⊆ shore I a → shore I a ⊆ shore I b := by
    simp only [R,List.mem_filter,List.all_eq_true,imp_test,contained_spec]
  obtain ⟨A,ha,hmin⟩ := exists_min_image _ Finset.card hl
  obtain ⟨a,hrow,rfl⟩ := (mem_shores ..).mp ha
  have hmem : a ∈ R := by
    refine (hr a).mpr ⟨hrow,fun b hb hba => ?_⟩
    exact (eq_of_subset_of_card_le hba (hmin _ ((mem_shores ..).mpr ⟨b,hb,rfl⟩))).symm.subset
  obtain ⟨hf,hsub⟩ := (hr (leaf I rows)).mp (first_mem R [] hmem)
  refine ⟨(mem_shores ..).mpr ⟨_,hf,rfl⟩,fun S hs => ?_⟩
  obtain ⟨b,hb,rfl⟩ := (mem_shores ..).mp hs
  exact hsub b hb

theorem hits_spec (a : List ℕ) (e : Entry I.2.2) :
    hits M a e.val = true ↔ e ∈ coverBoundary I h M (shore I a) := by
  rw [hits,Bool.and_eq_true,crosses_paid I h,decide_eq_true_eq,coverBoundary,
    mem_inter,mem_selection]

theorem shared_spec (a b : List ℕ) :
    shared I M a b = true ↔
      (coverBoundary I h M (shore I a) ∩ coverBoundary I h M (shore I b)).Nonempty := by
  rw [shared,List.any_eq_true]
  constructor
  · rintro ⟨e,he,hits⟩
    obtain ⟨ha,hb⟩ := Bool.and_eq_true _ _ |>.mp hits
    exact ⟨⟨e,he⟩,mem_inter.mpr ⟨(hits_spec I h M a _).mp ha,(hits_spec I h M b _).mp hb⟩⟩
  · rintro ⟨e,he⟩
    exact ⟨e.val,e.property,(Bool.and_eq_true _ _).mpr
      ⟨(hits_spec I h M a e).mpr (mem_inter.mp he).1,
       (hits_spec I h M b e).mpr (mem_inter.mp he).2⟩⟩

local notation "B" => coverBoundary I h M
local notation "L" => shores I rows

theorem far_spec (a : List ℕ) (e : Entry I.2.2) :
    far I M rows a e.val = true ↔ e ∈ B (shore I a) ∧
      ∀ S ∈ L, shore I a ⊆ S → (B (shore I a) ∩ B S).Nonempty → e ∈ B S := by
  simp only [far,Bool.and_eq_true,hits_spec I h,List.all_eq_true,imp_test,
    contained_spec,shared_spec I h,and_imp]
  refine and_congr_right fun _ => ?_
  constructor
  · intro ht S hs
    obtain ⟨b,hb,rfl⟩ := (mem_shores ..).mp hs
    exact ht b hb
  · exact fun ht b hb => ht _ ((mem_shores ..).mpr ⟨b,hb,rfl⟩)

/-- The selected row is a labelled edge of a minimal shore, and also of
each ancestor sharing a boundary label with that shore. -/
theorem pick_spec (hl : IsLaminar L) (hne : ∀ S ∈ L, S.Nonempty)
    (hb : ∀ S ∈ L, (B S).Nonempty)
    (hint : ∀ A ∈ L, ∀ S ∈ L, ∀ T ∈ L, A ⊆ S → S ⊆ T → B A ∩ B T ⊆ B S)
    (hlive : (shores I rows).Nonempty) :
    ∃ A ∈ L, ∃ e : Entry I.2.2, pick I M rows = e.val ∧ e ∈ B A ∧
      (∀ S ∈ L, S ⊆ A → A ⊆ S) ∧
      ∀ S ∈ L, A ⊆ S → (B A ∩ B S).Nonempty → e ∈ B S := by
  obtain ⟨ha,hmin⟩ := leaf_spec I rows hlive
  obtain ⟨e,he,hmax⟩ := farthest_label hl hne hb hint ha
  have he' : e.val ∈ I.2.2.filter (far I M rows (leaf I rows)) :=
    List.mem_filter.mpr ⟨e.property,(far_spec I h M rows _ e).mpr ⟨he,hmax⟩⟩
  have hchosen : pick I M rows ∈ I.2.2.filter (far I M rows (leaf I rows)) :=
    first_mem _ _ he'
  obtain ⟨hf,hchosen⟩ := List.mem_filter.mp hchosen
  obtain ⟨hf',hmax'⟩ := (far_spec I h M rows _ ⟨_,hf⟩).mp hchosen
  exact ⟨_,ha,⟨_,hf⟩,rfl,hf',hmin,hmax'⟩

end Pick
end MAP.Backend.Thin
