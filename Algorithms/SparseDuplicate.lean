/- SPDX-License-Identifier: Apache-2.0 -/
module

public import SparseCopies
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Decoding the optional copies

Each optional row projects to a unique original row. Duplicating the
numerator list preserves the value on each copy. Projecting selected
keys returns an original label exactly when at least one of its copies
was purchased.
-/

@[expose] public section
namespace MAP.Backend.Thin

open Finset

variable (I : Input) (h : Valid I) (T M : List ℕ) (dbl : Bool)

private theorem freeTag_div (i : ℕ) : freeTag i / 2 = i := by unfold freeTag; omega
private theorem paidTag_div (i : ℕ) : paidTag i / 2 = i := by unfold paidTag; omega

variable {R : Type*} [AddCommMonoid R]

private theorem sum_table {vs : List ℕ} {t : Table} (ht : ValidTable vs t) (f : Row → R) :
    (∑ e : Entry t, f e.val) = (t.map f).sum := by
  have he : t.toFinset = (univ : Finset (Entry t)).image Subtype.val := by
    ext e
    rw [List.mem_toFinset,mem_image]
    exact ⟨fun h => ⟨⟨e,h⟩,mem_univ _,rfl⟩,fun ⟨i,_,hi⟩ => hi ▸ i.property⟩
  rw [← List.sum_toFinset _ (ht.1.of_map Prod.fst),he,sum_image Subtype.val_injective.injOn]

include h in
theorem sum_original (g : Entry I.2.2 → R) :
    (∑ e : Entry (optional I dbl), g (original I dbl e)) = d dbl • ∑ e, g e := by
  let f (r : Row) := if hr : r ∈ I.2.2 then g ⟨r,hr⟩ else 0
  have hf (e : Entry I.2.2) : g e = f e.val := by simp [f,e.property]
  simp_rw [hf]
  change (∑ e : Entry (optional I dbl), f (e.val.1 / 2,e.val.2)) = _
  rw [sum_table (optional_valid I h dbl) (fun r => f (r.1 / 2,r.2)),sum_table h.2 f]
  cases dbl <;> simp [optional,List.map_map,Function.comp_def,freeTag_div,paidTag_div,d,two_smul]

theorem back_sublist (ys : List ℕ) :
    (back I dbl ys).Sublist (I.2.2.map Prod.fst) :=
  List.filter_sublist.map Prod.fst

theorem mem_back (ys : List ℕ) (e : Entry I.2.2) :
    e.val.1 ∈ back I dbl ys ↔
      freeTag e.val.1 ∈ ys ∨ (dbl = true ∧ paidTag e.val.1 ∈ ys) := by
  simp only [back,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨r,⟨_,hr⟩,he⟩
    rwa [← he]
  exact fun h => ⟨_,⟨e.property,h⟩,rfl⟩

include h in
theorem selection_back (ys : List ℕ) :
    selection I.2.2 (back I dbl ys) =
      (selection (optional I dbl) ys).image (original I dbl) := by
  ext e
  rw [mem_selection,mem_back,mem_image]
  constructor
  · rintro (he | ⟨hd,he⟩)
    · let f : Entry (optional I dbl) := ⟨(freeTag e.val.1,e.val.2),
        List.mem_append_left _ (List.mem_map.mpr ⟨_,e.property,rfl⟩)⟩
      exact ⟨f,(mem_selection _ _).mpr he,key_injective h.2 (freeTag_div e.val.1)⟩
    · let f : Entry (optional I dbl) := ⟨(paidTag e.val.1,e.val.2),
        List.mem_append_right _ (by
          rw [ite_eq_left hd]
          exact List.mem_map.mpr ⟨_,e.property,rfl⟩)⟩
      exact ⟨f,(mem_selection _ _).mpr he,key_injective h.2 (paidTag_div e.val.1)⟩
  · rintro ⟨⟨r,hr⟩,hs,rfl⟩
    rw [mem_selection] at hs
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hr
      left
      simpa only [original,freeTag_div] using hs
    · split at hr
      next hd =>
        obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hr
        exact .inr ⟨hd,by simpa only [original,paidTag_div] using hs⟩
      contradiction

include h in
private theorem dup_index (p : Face.Point) (hp : p.1.length = I.2.2.length)
    (i : Fin (optional I dbl).length) :
    ∃ j : Fin I.2.2.length,
      original I dbl (Face.indexEquiv (optional I dbl) (optional_valid I h dbl) i) =
        Face.indexEquiv I.2.2 h.2 j ∧
      (dup dbl p).1.getD i.val 0 = p.1.getD j.val 0 := by
  obtain ⟨i,hi'⟩ := i
  by_cases hl : i < I.2.2.length
  · have hx : i < p.1.length := hp.symm ▸ hl
    refine ⟨⟨i,hl⟩,?_,?_⟩
    · apply Subtype.ext
      simp only [original,Face.indexEquiv_get,List.get_eq_getElem]
      simp only [optional]
      rw [List.getElem_append_left (by simpa using hl),List.getElem_map]
      simp only [freeTag_div]
    · simp only [List.getD,dup,List.getElem?_append_left hx]
  have hd : dbl = true := by
    cases dbl
    · have hlt := hi'
      rw [optional_length,d] at hlt
      simp at hlt
      contradiction
    rfl
  subst dbl
  rw [optional_length,d] at hi'
  simp only [ite_true] at hi'
  have hj : i - I.2.2.length < I.2.2.length := by omega
  refine ⟨⟨_,hj⟩,?_,?_⟩
  · apply Subtype.ext
    simp only [original,Face.indexEquiv_get,List.get_eq_getElem]
    simp only [optional,ite_true]
    rw [List.getElem_append_right (by simpa using le_of_not_gt hl),
      List.getElem_map]
    simp only [paidTag_div,List.length_map]
  · have hh : p.1.length ≤ i := by omega
    simp only [List.getD,dup,ite_true,List.getElem?_append_right hh,hp]

theorem decode_dup (p : Face.Point) (hp : p.1.length = I.2.2.length)
    (e : Entry (optional I dbl)) :
    Face.decode (aux I T M dbl) (aux_valid I h T M dbl) (dup dbl p) e =
      Face.decode I h p (original I dbl e) := by
  obtain ⟨i,rfl⟩ := (Face.indexEquiv (optional I dbl) (optional_valid I h dbl)).surjective e
  obtain ⟨j,hj,hx⟩ := dup_index I h dbl p hp i
  rw [hj,Face.decode_get]
  exact (Face.decode_get (aux I T M dbl) (aux_valid I h T M dbl) (dup dbl p) i).trans
    (by rw [hx]; rfl)

end MAP.Backend.Thin
