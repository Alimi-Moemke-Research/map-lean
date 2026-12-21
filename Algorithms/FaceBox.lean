/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FaceCore
import FaceOps
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Separation for the coordinate constraints

Each lower bound uses a unit vector. The optional upper bounds use
negative unit vectors and right side minus one. The same inequalities
apply to all numerators after multiplication by the common denominator.
-/

@[expose] public section
namespace MAP.Backend.Face

open Finset Turing.MultiTapeTM

def unit (n i : ℕ) : Vec :=
  (List.range n).map fun j => if j = i then 1 else 0

def boxRows (n : ℕ) (boxed : Bool) : Set Row :=
  {r | ∃ i : Fin n, r = (unit n i.val,0) ∨
    (boxed = true ∧ r = ((unit n i.val).map Neg.neg,-1))}

@[simp] theorem unit_length (n i : ℕ) : (unit n i).length = n := by simp [unit]

theorem unit_get {n i j : ℕ} (hj : j < n) :
    (unit n i).getD j 0 = if j = i then 1 else 0 := by
  simp [unit,List.getD,hj]

theorem negUnit_get {n i j : ℕ} (hj : j < n) :
    ((unit n i).map Neg.neg).getD j 0 = if j = i then -1 else 0 := by
  simp [unit,List.getD,hj]
  split <;> simp

theorem dot_unit {n i : ℕ} (v : Vec) (hi : i < n) :
    dot (unit n i) v = v.getD i 0 := by
  rw [dot_eq (unit_length _ _),sum_eq_single (⟨i,hi⟩ : Fin n)]
  · rw [unit_get hi,ite_eq_left rfl,one_mul]
  · intro j _ hj
    have hne : j.val ≠ i := fun h => hj (Fin.ext h)
    rw [unit_get j.isLt,ite_eq_right hne,zero_mul]
  simp

theorem dot_negUnit {n i : ℕ} (v : Vec) (hi : i < n) :
    dot ((unit n i).map Neg.neg) v = -v.getD i 0 := by
  have hn : ((unit n i).map Neg.neg).length = n := by simp
  rw [dot_eq hn,sum_eq_single (⟨i,hi⟩ : Fin n)]
  · rw [negUnit_get hi,ite_eq_left rfl,neg_one_mul]
  · intro j _ hj
    have hne : j.val ≠ i := fun h => hj (Fin.ext h)
    rw [negUnit_get j.isLt,ite_eq_right hne,zero_mul]
  simp

theorem boxSmall {n : ℕ} {boxed : Bool} {r : Row} (hr : r ∈ boxRows n boxed) :
    Small n r.1 := by
  obtain ⟨i,rfl | ⟨_,rfl⟩⟩ := hr
  · refine ⟨unit_length _ _,?_⟩
    intro z hz
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
    split <;> simp
  · refine ⟨by simp,?_⟩
    intro z hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
    split <;> simp

theorem box_iff (n : ℕ) (boxed : Bool) (p : Point) :
    (∀ r ∈ boxRows n boxed, 0 ≤ slack r p) ↔
      ∀ i : Fin n, 0 ≤ p.1.getD i.val 0 ∧ (boxed = true → p.1.getD i.val 0 ≤ (p.2 : ℤ)) := by
  constructor
  · intro h i
    have hl := h _ ⟨i,.inl rfl⟩
    refine ⟨by simpa [slack,dot_unit p.1 i.isLt] using hl,?_⟩
    intro hb
    have hu := h _ ⟨i,.inr ⟨hb,rfl⟩⟩
    simp only [slack,dot_negUnit p.1 i.isLt] at hu
    omega
  · rintro h _ ⟨i,rfl | ⟨hb,rfl⟩⟩
    · simpa [slack,dot_unit p.1 i.isLt] using (h i).1
    simp only [slack,dot_negUnit p.1 i.isLt]
    have := (h i).2 hb
    omega


/-- List all applicable coordinate inequalities in index order. -/
def boxList (n : ℕ) (boxed : Bool) : List Row :=
  ((List.range n).map fun i => (unit n i,0)) ++
    if boxed then (List.range n).map fun i => ((unit n i).map Neg.neg,-1) else []

theorem mem_boxList {r : Row} {n : ℕ} {boxed : Bool} :
    r ∈ boxList n boxed ↔ r ∈ boxRows n boxed := by
  simp only [boxList,List.mem_append,List.mem_map,List.mem_range]
  constructor
  · rintro (⟨i,hi,rfl⟩ | h)
    · exact ⟨⟨i,hi⟩,.inl rfl⟩
    split at h
    next hb =>
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
      exact ⟨⟨i,List.mem_range.mp hi⟩,.inr ⟨hb,rfl⟩⟩
    contradiction
  · rintro ⟨i,rfl | ⟨hb,rfl⟩⟩
    · exact .inl ⟨i.val,i.isLt,rfl⟩
    right
    rw [ite_eq_left hb]
    exact List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩

/-- Return the first violated constraint, using the zero row on success. -/
def boxSep (boxed : Bool) (p : Point) : Row :=
  ((boxList p.1.length boxed).filter fun r => decide (slack r p < 0)).headD ([],0)

theorem boxSep_spec (n : ℕ) (boxed : Bool) : Separates n (boxRows n boxed) (boxSep boxed) := by
  intro p hn _
  let L := (boxList n boxed).filter fun r => decide (slack r p < 0)
  have mem (r : Row) : r ∈ L ↔ r ∈ boxRows n boxed ∧ slack r p < 0 := by
    rw [List.mem_filter,mem_boxList,decide_eq_true_eq]
  have he : boxSep boxed p = L.headD ([],0) := by rw [boxSep,hn]
  rw [he]
  cases hL : L with
  | nil =>
    have hvalid : ∀ r ∈ boxRows n boxed, 0 ≤ slack r p := by
      intro r hr
      exact le_of_not_gt fun h => List.ne_nil_of_mem ((mem r).mpr ⟨hr,h⟩) hL
    have hz : slack ([],0) p = 0 := by
      simp only [slack,dot_eq (u := []) (n := 0) rfl]
      simp
    exact ⟨iff_of_true hz.ge hvalid,fun h => (not_lt.mpr hz.ge h).elim⟩
  | cons r rs =>
    have h := (mem r).mp (by rw [hL]; exact List.mem_cons_self)
    exact ⟨iff_of_false (not_le.mpr h.2) (fun hv => (not_le.mpr h.2) (hv r h.1)),
      fun _ => h.1⟩

@[fun_prop] theorem unit_polytime :
    ComputableInPolyTime (fun x : ℕ × ℕ => unit x.1 x.2)
      (encProd encUnary encUnary) encVec := by
  unfold unit
  fun_prop

@[fun_prop] theorem boxList_polytime :
    ComputableInPolyTime (fun x : ℕ × Bool => boxList x.1 x.2)
      (encProd encUnary encBool) (encList encRow) := by
  unfold boxList
  fun_prop

@[fun_prop] theorem boxSep_polytime :
    ComputableInPolyTime (fun x : Bool × Point => boxSep x.1 x.2)
      (encProd encBool encPoint) encRow := by
  have hb := ComputableInPolyTime.fst encBool encPoint
  have hp := ComputableInPolyTime.snd encBool encPoint
  have hn := (ComputableInPolyTime.length encIntBin (encL := encVec)).comp hp.fst'
  have hl := boxList_polytime.comp (hn.prod hb)
  have ht := ComputableInPolyTime.intBin_lt' slack_polytime (ComputableInPolyTime.const 0)
  have hc := ht.comp ((ComputableInPolyTime.snd encPoint encRow).prod
    (ComputableInPolyTime.fst encPoint encRow))
  have hf := ComputableInPolyTime.filterWith hc hp hl
  exact (ComputableInPolyTime.headD (encA := encRow) ([],0)).comp hf

end MAP.Backend.Face
