/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FaceDecode
public import FaceFrozen
public import FaceWalkSpec
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.GetD

/-!
# Keeping integral coordinates fixed during a face walk

Each pin is the reverse inequality of a box constraint. The pin and
its box constraint therefore force equality, even if a new point uses
a different denominator. At a tight pin the opposite box constraint
already imposes the same equation on a direction.
-/

@[expose] public section
namespace MAP.Backend.Face

open Finset

variable {n : ℕ} {rows : Set Row} {p v : Point}

theorem Valid.pin (hp : Valid n rows p) : Valid n (rows ∪ pins n p) p := by
  refine ⟨hp.1,hp.2.1,Set.forall_mem_union.mpr ⟨hp.2.2,(pins_iff n p p).mpr ?_⟩⟩
  exact fun _ => ⟨fun h => h.le,fun h => h.ge⟩

theorem Valid.unpin (hv : Valid n (rows ∪ pins n p) v) : Valid n rows v :=
  ⟨hv.1,hv.2.1,fun r hr => hv.2.2 r (.inl hr)⟩

theorem Valid.pinned_get (hv : Valid n (boxRows n true ∪ rows ∪ pins n p) v) (i : Fin n) :
    (p.1.getD i.val 0 = 0 → v.1.getD i.val 0 = 0) ∧
    (p.1.getD i.val 0 = (p.2 : ℤ) → v.1.getD i.val 0 = (v.2 : ℤ)) := by
  have hb := (box_iff n true v).mp (fun r hr => hv.2.2 r (.inl (.inl hr))) i
  have hf := (pins_iff n p v).mp (fun r hr => hv.2.2 r (.inr hr)) i
  exact ⟨fun h => le_antisymm (hf.1 h) hb.1,fun h => le_antisymm (hb.2 rfl) (hf.2 h)⟩

private theorem neg_normal (a : Vec) (y : Fin n → ℝ) :
    (∑ i : Fin n, ((a.map Neg.neg).getD i.val 0 : ℝ) * y i) =
      -(∑ i : Fin n, (a.getD i.val 0 : ℝ) * y i) := by
  have he (i : ℕ) : (a.map Neg.neg).getD i 0 = -a.getD i 0 := by
    simpa only [neg_zero] using List.getD_map a 0 (n := i) Neg.neg
  simp only [he,Int.cast_neg,neg_mul,sum_neg_distrib]

/-- Tight box normals already imply the equations from tight pins. -/
theorem Basic.unpin (hb : Basic n (boxRows n true ∪ rows ∪ pins n p) v) :
    Basic n (boxRows n true ∪ rows) v := by
  intro y hy
  refine hb y (fun r hr ht => ?_)
  rcases hr with hr | hr
  · exact hy r hr ht
  obtain ⟨i,⟨_,rfl⟩|⟨_,rfl⟩⟩ := hr
  · have h := hy (unit n i.val,0) (.inl ⟨i,.inl rfl⟩) (by
      simp only [slack,dot_unit v.1 i.isLt,dot_negUnit v.1 i.isLt] at ht ⊢
      omega)
    dsimp only at h ⊢
    rw [neg_normal,h,neg_zero]
  · have h := hy ((unit n i.val).map Neg.neg,-1) (.inl ⟨i,.inr ⟨rfl,rfl⟩⟩) (by
      simp only [slack,dot_unit v.1 i.isLt,dot_negUnit v.1 i.isLt] at ht ⊢
      omega)
    simpa only [neg_normal,neg_eq_zero] using h

/-- An integral coordinate retains its decoded value throughout the pinned face. -/
theorem decode_pinned (I : Input) (h : Backend.Valid I) {k : ℕ}
    (hp : Valid I.2.2.length (boxRows I.2.2.length true ∪ cutRows I k) p)
    (hv : Valid I.2.2.length (boxRows I.2.2.length true ∪ cutRows I k ∪ pins I.2.2.length p) v)
    (e : Entry I.2.2)
    (he : decode I h p e = 0 ∨ decode I h p e = 1) :
    decode I h v e = decode I h p e := by
  obtain ⟨i,rfl⟩ := (indexEquiv I.2.2 h.2).surjective e
  have hdp : (p.2 : ℝ) ≠ 0 := by exact_mod_cast hp.2.1.ne'
  have hdv : (v.2 : ℝ) ≠ 0 := by exact_mod_cast hv.2.1.ne'
  rw [decode_get,decode_get]
  rw [decode_get] at he
  rcases he with hz|ho
  · rw [hz]
    rw [div_eq_iff hdp,zero_mul] at hz
    rw [(hv.pinned_get i).1 (by exact_mod_cast hz),Int.cast_zero,zero_div]
  · rw [ho]
    rw [div_eq_iff hdp,one_mul] at ho
    rw [(hv.pinned_get i).2 (by exact_mod_cast ho),Int.cast_natCast,div_self hdv]

end MAP.Backend.Face
