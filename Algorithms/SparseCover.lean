/- SPDX-License-Identifier: Apache-2.0 -/
module

public import SparsePick
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range

/-!
# An executable cover of a laminar family

Each step emits one key and removes all shores hit by that key. The state
is a sublist of the original rows. This bounds its encoding even for
invalid inputs. In a valid run the marked shores on each chain have
pairwise disjoint boundaries.
-/

@[expose] public section
namespace MAP.Backend.Thin

open Finset MAP.Laminar Turing.MultiTapeTM

namespace Pick

variable (I : Input) (M : List ℕ) (rows : Rows)

def step : Rows :=
  rows.filter fun b => !hits M b (pick I M rows)

def emit : List ℕ :=
  if rows.isEmpty then [] else [(pick I M rows).1]

def run (n : ℕ) : List ℕ :=
  (List.range n).flatMap fun i => emit I M ((step I M)^[i] rows)

theorem run_succ (n : ℕ) :
    run I M rows (n+1) = emit I M rows ++ run I M (step I M rows) n := by
  simp only [run,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map,
    Function.iterate_succ_apply,Function.iterate_zero_apply]

theorem run_nil (n : ℕ) : run I M [] n = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [run_succ,emit,step,ih]

@[fun_prop] theorem step_polytime :
    ComputableInPolyTime (fun x : Data => step x.1.1 x.1.2 x.2)
      encData encRows := by
  have hp := ComputableInPolyTime.fst encData encNames
  have hb := ComputableInPolyTime.snd encData encNames
  have ht := hits_polytime.comp ((hp.fst'.snd'.prod hb).prod (pick_polytime.comp hp))
  exact ComputableInPolyTime.filterWith (ComputableInPolyTime.bool_not.comp ht)
    ComputableInPolyTime.id' (ComputableInPolyTime.id' (encIn := encData)).snd'

@[fun_prop] theorem emit_polytime :
    ComputableInPolyTime (fun x : Data => emit x.1.1 x.1.2 x.2)
      encData encNames := by
  have hempty : ComputableInPolyTime (fun x : Data => x.2.isEmpty)
      encData encBool := by fun_prop
  have nil := ComputableInPolyTime.const (encIn := encData) (encOut := encNames) []
  exact hempty.ite nil (ComputableInPolyTime.cons' pick_polytime.fst' nil)

theorem visit_polytime :
    ComputableInPolyTime (fun x : Data × ℕ => (step x.1.1.1 x.1.1.2)^[x.2] x.1.2)
      (encProd encData encUnary) encRows := by
  have hd := ComputableInPolyTime.fst encData encUnary
  refine ComputableInPolyTime.iterateWith (α := Data × ℕ) (β := Rows) (π := Input × List ℕ)
    (encIn := encProd encData encUnary) (encState := encRows) (encPar := encProd encInput encNames)
    (par := fun x => x.1.1) (count := Prod.snd) (step := fun d => step d.1 d.2)
    (init := fun x => x.1.2) (bound := fun x => (encRows x.1.2).length)
    hd.fst' (ComputableInPolyTime.snd encData encUnary) hd.snd' step_polytime
    hd.snd'.polyBounded_length ?_
  intro x i hi
  clear hi
  apply length_encList_sublist
  induction i with
  | zero => exact List.Sublist.refl _
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact List.filter_sublist.trans ih

end Pick

open Pick

/-- Cover all the input shores by paid labels from the list M. -/
def cover (I : Input) (M : List ℕ) (rows : List (List ℕ)) : List ℕ :=
  run I M rows rows.length

@[fun_prop] theorem cover_polytime :
    ComputableInPolyTime (fun x : (Input × List ℕ) × List (List ℕ) => cover x.1.1 x.1.2 x.2)
      (encProd (encProd encInput encNames) (encList encNames)) encNames := by
  have hd := ComputableInPolyTime.fst encData encUnary
  have hr := (ComputableInPolyTime.id' (encIn := encData)).snd'
  exact ComputableInPolyTime.flatMapWithInput (encIn := encData)
    (encA := encUnary) (encB := encNat) (list := fun d => List.range d.2.length)
    (f := fun d i => emit d.1.1 d.1.2 ((step d.1.1 d.1.2)^[i] d.2))
    (ComputableInPolyTime.range.comp ((ComputableInPolyTime.length encNames).comp hr))
    (emit_polytime.comp (hd.fst'.prod visit_polytime))

variable (I : Input) (h : Valid I) (M : List ℕ) (rows : List (List ℕ))

local notation "B" => coverBoundary I h M
local notation "L" => shores I rows

private theorem shores_step {e : Entry I.2.2} (he : pick I M rows = e.val) :
    shores I (step I M rows) = (shores I rows).filter fun S => e ∉ B S := by
  ext S
  rw [mem_shores,mem_filter,mem_shores,Pick.step,he]
  constructor
  · rintro ⟨b,hb,rfl⟩
    obtain ⟨hb,hn⟩ := List.mem_filter.mp hb
    refine ⟨⟨b,hb,rfl⟩,fun hh => ?_⟩
    rw [(hits_spec I h M b e).mpr hh] at hn
    contradiction
  · rintro ⟨⟨b,hb,rfl⟩,hn⟩
    refine ⟨b,List.mem_filter.mpr ⟨hb,?_⟩,rfl⟩
    rw [Bool.eq_false_iff.mpr (mt (hits_spec I h M b e).mp hn)]
    rfl

include h in
private theorem selection_cons (xs : List ℕ) (e : Entry I.2.2) :
    selection I.2.2 (e.val.1 :: xs) = insert e (selection I.2.2 xs) := by
  ext f
  rw [mem_selection,List.mem_cons,mem_insert,mem_selection,(key_injective h.2).eq_iff]

private theorem run_empty (hl : ¬ (shores I rows).Nonempty) (n : ℕ) :
    selection I.2.2 (run I M rows n) = ∅ := by
  have hr : rows = [] := by
    cases rows with
    | nil => rfl
    | cons b bs => exact (hl ⟨_,(mem_shores ..).mpr ⟨b,List.mem_cons_self,rfl⟩⟩).elim
  rw [hr,run_nil]
  ext
  simp

private theorem run_spec (hl : IsLaminar L) (hne : ∀ S ∈ L, S.Nonempty)
    (hb : ∀ S ∈ L, (B S).Nonempty)
    (hint : ∀ A ∈ L, ∀ S ∈ L, ∀ T ∈ L, A ⊆ S → S ⊆ T → B A ∩ B T ⊆ B S)
    (n : ℕ) (hn : (shores I rows).card ≤ n) :
    let P := selection I.2.2 (run I M rows n)
    ∃ D ⊆ L, P.card = D.card ∧
      (∀ S ∈ L, (P ∩ B S).Nonempty) ∧ (∀ e ∈ P, ∃ S ∈ L, e ∈ B S) ∧
      ∀ S ∈ D, ∀ T ∈ D, T ⊂ S → Disjoint (B S) (B T) := by
  induction n generalizing rows with
  | zero =>
    have hempty := card_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
    rw [run_empty I M rows (by simp [hempty]),hempty]
    exact ⟨∅,by simp⟩
  | succ n ih =>
    by_cases hlive : (shores I rows).Nonempty
    case neg =>
      rw [run_empty I M rows hlive,not_nonempty_iff_eq_empty.mp hlive]
      exact ⟨∅,by simp⟩
    obtain ⟨A,ha,e,he,heA,hmin,hmax⟩ := pick_spec I h M rows hl hne hb hint hlive
    have hr : rows.isEmpty = false := by
      cases rows with
      | nil => simp [shores] at hlive
      | cons => rfl
    rw [run_succ,emit,hr,he]
    simp only [Bool.false_eq_true,ite_false,List.singleton_append,selection_cons I h]
    let K := shores I (step I M rows)
    have memK {S : Finset (Vtx I)} : S ∈ K ↔ S ∈ shores I rows ∧ e ∉ B S := by
      rw [show K = _ from shores_step I h M rows he, mem_filter]
    have hk : K ⊂ shores I rows :=
      ⟨fun _ ht => (memK.mp ht).1,fun hs => (memK.mp (hs ha)).2 heA⟩
    have hlen : K.card ≤ n := Nat.le_of_lt_succ ((card_lt_card hk).trans_le hn)
    obtain ⟨D,hd,hcard,hcover,hmem,hsep⟩ := ih (step I M rows) (hl.mono hk.1)
      (fun S hs => hne S (hk.1 hs)) (fun S hs => hb S (hk.1 hs))
      (fun A h S h' T h'' => hint A (hk.1 h) S (hk.1 h') T (hk.1 h'')) hlen
    have had : A ∉ D := fun h => (memK.mp (hd h)).2 heA
    have hep : e ∉ selection I.2.2 (run I M (step I M rows) n) := by
      intro hp
      obtain ⟨S,hs,hh⟩ := hmem e hp
      exact (memK.mp hs).2 hh
    refine ⟨insert A D,insert_subset ha (hd.trans hk.1),?_,?_,?_,?_⟩
    · rw [card_insert_of_notMem had,card_insert_of_notMem hep,hcard]
    · intro S hs
      by_cases h : e ∈ B S
      · exact ⟨e,mem_inter.mpr ⟨mem_insert_self ..,h⟩⟩
      exact (hcover S (memK.mpr ⟨hs,h⟩)).mono
        (inter_subset_inter_right (subset_insert _ _))
    · intro f hf
      rcases mem_insert.mp hf with rfl | hf
      · exact ⟨A,ha,heA⟩
      obtain ⟨S,hs,hh⟩ := hmem f hf
      exact ⟨S,hk.1 hs,hh⟩
    · intro S hs' T ht' hts
      rcases mem_insert.mp hs' with rfl | hs
      · have htL := insert_subset ha (hd.trans hk.1) ht'
        exact (hts.2 (hmin T htL hts.1)).elim
      rcases mem_insert.mp ht' with rfl | ht
      · obtain ⟨hsL,hn⟩ := memK.mp (hd hs)
        exact disjoint_left.mpr fun f hf hg => hn (hmax S hsL hts.1 ⟨f,mem_inter.mpr ⟨hg,hf⟩⟩)
      exact hsep S hs T ht hts

/-- The selected labels cover every shore. Comparable parent and child
marks have disjoint boundaries, as required for the counting argument. -/
theorem cover_spec (hl : IsLaminar L) (hne : ∀ S ∈ L, S.Nonempty)
    (hb : ∀ S ∈ L, (B S).Nonempty)
    (hint : ∀ A ∈ L, ∀ S ∈ L, ∀ T ∈ L, A ⊆ S → S ⊆ T → B A ∩ B T ⊆ B S) :
    let P := selection I.2.2 (cover I M rows)
    ∃ D ⊆ L, P.card ≤ D.card ∧
      (∀ S ∈ L, (P ∩ B S).Nonempty) ∧ (∀ e ∈ P, ∃ S ∈ L, e ∈ B S) ∧
      ∀ S ∈ D, ∀ T ∈ children D S, Disjoint (B S) (B T) := by
  have hn : (shores I rows).card ≤ rows.length :=
    card_image_le.trans (List.toFinset_card_le _)
  obtain ⟨D,hd,hcard,hcover,hmem,hsep⟩ := run_spec I h M rows hl hne hb hint _ hn
  exact ⟨D,hd,hcard.le,hcover,hmem,fun S hs T ht =>
    hsep S hs T (children_subset D S ht) (child_ssubset ht)⟩

end MAP.Backend.Thin
