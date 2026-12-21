/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FaceSeparation
import FaceOps
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Preserving integral coordinates in the boxed cut system

For each zero or one in the starting point, add the reverse of the
tight box inequality. The new inequalities keep these coordinates
fixed during the walk, even as the denominator changes.
-/

@[expose] public section
namespace MAP.Backend.Face

open Turing.MultiTapeTM

def pins (n : ℕ) (p : Point) : Set Row :=
  {r | ∃ i : Fin n,
    (p.1.getD i.val 0 = 0 ∧ r = ((unit n i.val).map Neg.neg,0)) ∨
    (p.1.getD i.val 0 = p.2 ∧ r = (unit n i.val,1))}

theorem pins_iff (n : ℕ) (p v : Point) :
    (∀ r ∈ pins n p, 0 ≤ slack r v) ↔ ∀ i : Fin n,
      (p.1.getD i.val 0 = 0 → v.1.getD i.val 0 ≤ 0) ∧
      (p.1.getD i.val 0 = p.2 → (v.2 : ℤ) ≤ v.1.getD i.val 0) := by
  constructor
  · intro h i
    constructor
    · intro hz
      have hr := h _ ⟨i,.inl ⟨hz,rfl⟩⟩
      simpa [slack,dot_negUnit v.1 i.isLt] using hr
    · intro ho
      have hr := h _ ⟨i,.inr ⟨ho,rfl⟩⟩
      simpa [slack,dot_unit v.1 i.isLt,sub_nonneg] using hr
  · rintro h _ ⟨i,⟨hz,rfl⟩ | ⟨ho,rfl⟩⟩
    · simpa [slack,dot_negUnit v.1 i.isLt] using (h i).1 hz
    · simpa [slack,dot_unit v.1 i.isLt,sub_nonneg] using (h i).2 ho

def pinList (n : ℕ) (p : Point) : List Row :=
  (((List.range n).filter fun i => decide (p.1.getD i 0 = 0)).map fun i =>
    ((unit n i).map Neg.neg,0)) ++
  (((List.range n).filter fun i => decide (p.1.getD i 0 = p.2)).map fun i =>
    (unit n i,1))

theorem mem_pinList {r : Row} {n : ℕ} {p : Point} :
    r ∈ pinList n p ↔ r ∈ pins n p := by
  simp only [pinList,List.mem_append,List.mem_map,List.mem_filter,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro (⟨i,⟨hi,hz⟩,rfl⟩ | ⟨i,⟨hi,ho⟩,rfl⟩)
    · exact ⟨⟨i,hi⟩,.inl ⟨hz,rfl⟩⟩
    · exact ⟨⟨i,hi⟩,.inr ⟨ho,rfl⟩⟩
  · rintro ⟨i,⟨hz,rfl⟩ | ⟨ho,rfl⟩⟩
    · exact .inl ⟨i,⟨i.isLt,hz⟩,rfl⟩
    · exact .inr ⟨i,⟨i.isLt,ho⟩,rfl⟩

def pinSep (p v : Point) : Row :=
  ((pinList v.1.length p).filter fun r => decide (slack r v < 0)).headD ([],0)

theorem pinSep_spec (n : ℕ) (p : Point) : Separates n (pins n p) (pinSep p) := by
  intro v hv _
  let L := (pinList n p).filter fun r => decide (slack r v < 0)
  have mem (r : Row) : r ∈ L ↔ r ∈ pins n p ∧ slack r v < 0 := by
    rw [List.mem_filter,mem_pinList,decide_eq_true_eq]
  have he : pinSep p v = L.headD ([],0) := by rw [pinSep,hv]
  rw [he]
  cases hL : L with
  | nil =>
    have hvalid : ∀ r ∈ pins n p, 0 ≤ slack r v := by
      intro r hr
      exact le_of_not_gt fun h => List.ne_nil_of_mem ((mem r).mpr ⟨hr,h⟩) hL
    have hz : slack ([],0) v = 0 := by simp [slack,dot]
    exact ⟨iff_of_true hz.ge hvalid,fun h => (not_lt.mpr hz.ge h).elim⟩
  | cons r rs =>
    have h := (mem r).mp (by rw [hL]; exact List.mem_cons_self)
    exact ⟨iff_of_false (not_le.mpr h.2) (fun hv => (not_le.mpr h.2) (hv r h.1)),
      fun _ => h.1⟩

@[fun_prop] theorem pinList_polytime :
    ComputableInPolyTime (fun x : ℕ × Point => pinList x.1 x.2)
      (encProd encUnary encPoint) (encList encRow) := by
  unfold pinList
  fun_prop

@[fun_prop] theorem pinSep_polytime :
    ComputableInPolyTime (fun x : Point × Point => pinSep x.1 x.2)
      (encProd encPoint encPoint) encRow := by
  have hp := ComputableInPolyTime.fst encPoint encPoint
  have hv := ComputableInPolyTime.snd encPoint encPoint
  have hn := (ComputableInPolyTime.length encIntBin (encL := encVec)).comp hv.fst'
  have hl := pinList_polytime.comp (hn.prod hp)
  have ht := ComputableInPolyTime.intBin_lt' slack_polytime (ComputableInPolyTime.const 0)
  have hc := ht.comp ((ComputableInPolyTime.snd encPoint encRow).prod
    (ComputableInPolyTime.fst encPoint encRow))
  have hf := ComputableInPolyTime.filterWith hc hv hl
  exact (ComputableInPolyTime.headD (encA := encRow) ([],0)).comp hf

abbrev Frozen := (Input × ℕ) × Point
abbrev encFrozen := encProd (encProd encInput encNat) encPoint

def freeze (z : Frozen) (v : Point) : Row :=
  let r := separate (z.1,true) v
  if slack r v < 0 then r else pinSep z.2 v

def frozenLimit (z : Frozen) : ℕ := limit (z.1,true)

@[fun_prop] theorem frozenLimit_polytime :
    ComputableInPolyTime frozenLimit encFrozen encNat := by
  have hp := ComputableInPolyTime.fst (encProd encInput encNat) encPoint
  exact limit_polytime.comp (hp.prod (ComputableInPolyTime.const true))

@[fun_prop] theorem freeze_polytime :
    ComputableInPolyTime (fun x : Frozen × Point => freeze x.1 x.2)
      (encProd encFrozen encPoint) encRow := by
  have hz := ComputableInPolyTime.fst encFrozen encPoint
  have hv := ComputableInPolyTime.snd encFrozen encPoint
  have hs := separate_polytime.comp
    ((hz.fst'.prod (ComputableInPolyTime.const true)).prod hv)
  have hc := pinSep_polytime.comp (hz.snd'.prod hv)
  have ht := ComputableInPolyTime.intBin_lt' (slack_polytime.comp (hs.prod hv)) (.const 0)
  have h := ComputableInPolyTime.ite ht hs hc
  simpa only [freeze,decide_eq_true_eq,Function.comp_apply] using! h

theorem freeze_spec (I : Input) (k : ℕ) (p : Point) (h : Backend.Valid I) :
    Separates I.2.2.length ((boxRows I.2.2.length true ∪ cutRows I k) ∪ pins I.2.2.length p)
      (freeze ((I,k),p)) := by
  intro v hlen hv
  obtain ⟨hb,hrow⟩ := separate_spec I k true h v hlen hv
  dsimp only [freeze]
  split
  next hneg =>
    have hr := hrow hneg
    exact ⟨iff_of_false (not_le_of_gt hneg) (fun hs => not_le_of_gt hneg (hs _ (.inl hr))),
      fun _ => .inl hr⟩
  next hnonneg =>
    have hb' := hb.mp (le_of_not_gt hnonneg)
    obtain ⟨hc,hm⟩ := pinSep_spec I.2.2.length p v hlen hv
    refine ⟨⟨?_,fun hs => hc.mpr fun r hr => hs r (.inr hr)⟩,fun ht => .inr (hm ht)⟩
    intro ht r hr
    exact hr.elim (hb' r) (hc.mp ht r)

theorem frozen_rows_bound (I : Input) (k : ℕ) (p : Point) :
    ∀ r ∈ (boxRows I.2.2.length true ∪ cutRows I k) ∪ pins I.2.2.length p,
      Small I.2.2.length r.1 ∧ r.2.natAbs ≤ limit ((I,k),true) := by
  rintro r (hr | hp)
  · exact rows_bound I k true r hr
  obtain ⟨i,⟨_,rfl⟩ | ⟨_,rfl⟩⟩ := hp
  · have hb : ((unit I.2.2.length i.val).map Neg.neg,-1) ∈ boxRows I.2.2.length true :=
      ⟨i,.inr ⟨rfl,rfl⟩⟩
    have hs := boxSmall hb
    exact ⟨hs,Nat.zero_le _⟩
  · have hb : (unit I.2.2.length i.val,0) ∈ boxRows I.2.2.length true := ⟨i,.inl rfl⟩
    have hs := boxSmall hb
    exact ⟨hs,by simp [limit]⟩

end MAP.Backend.Face
