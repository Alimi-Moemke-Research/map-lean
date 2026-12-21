/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.AttachmentRatio
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Indexed cuts of the expanded attachment graph

Leaf i has color U i. The three triangle slots at v_{j+1} have colors
T j t c, for slot t and corner c. At j = 0 only the spine is present.
Colors of absent slots and indices outside the specified ranges are ignored.
Each term of the cut sum is one labelled edge. The final g-link goes to
the terminal leaf, and is omitted only in the integral purchase.
-/

@[expose] public section
namespace MAP.Attachment.Expanded
open Finset MAP.Lower

abbrev Color := Fin 3 → Fin 3 → Bool
abbrev Leaves := ℕ → Bool
abbrev Colors := ℕ → Color

def choice (s : ℕ → Choice) (j : ℕ) := if j = 0 then Choice.spine true 1 else s j

def weights (v : Fin 3 → ℝ) (x : ℕ → Table) (j : ℕ) : Table :=
  if j = 0 then fun _ => v else x j

def bit (a b : Bool) : ℕ := if a = b then 0 else 1

noncomputable def val (y : ℝ) (a b : Bool) : ℝ := y * bit a b

@[simp] theorem bit_self (a : Bool) : bit a a = 0 := ite_eq_left rfl
@[simp] theorem val_self (y : ℝ) (a : Bool) : val y a a = 0 := by simp [val]

def branchFree (a : Choice) (u : Bool) (t : Color) : ℕ :=
  if a.drop then bit u (t 0 0)
  else bit u (t 1 0) + bit (t 2 0) (t 0 0) +
       bit (t 1 1) (t 2 1) + bit (t 1 2) (t 2 2)

noncomputable def inside (a : Choice) (X : Table) (t : Color) : ℝ :=
  ∑ r, if a.present r then ∑ c : Fin 3, val (X r c) (t r (c+1)) (t r (c+2)) else 0

def fromSpine (U : Leaves) (T : Colors) (i : ℕ) : Bool :=
  if i = 0 then U 0 else T (i-1) 0 2

def toSpine (k : ℕ) (U : Leaves) (T : Colors) (i : ℕ) : Bool :=
  if i = k then U (k+1) else T i 0 1

def target (k : ℕ) (s : ℕ → Choice) (U : Leaves) (T : Colors) (i : ℕ) : Bool :=
  if i+1 = k then U (k+1) else T (i+1) (s (i+1)).slot (s (i+1)).port

noncomputable def cut (k : ℕ) (s : ℕ → Choice) (f g : ℕ → ℝ)
    (v : Fin 3 → ℝ) (x : ℕ → Table) (U : Leaves) (T : Colors) : ℝ :=
  (∑ i ∈ range (k+1), (bit (fromSpine U T i) (toSpine k U T i) : ℝ)) +
  (∑ i ∈ range (k+1), val (f i) (U i) (U (i+1))) +
  (∑ i ∈ range k, val (g i) (U i) (target k s U T i)) +
  (∑ j ∈ range k, ((branchFree (choice s j) (U (j+1)) (T j) : ℝ) +
    inside (choice s j) (weights v x j) (T j)))

def Proper (k : ℕ) (s : ℕ → Choice) (U : Leaves) (T : Colors) : Prop :=
  (∃ i ≤ k+1, U i ≠ U 0) ∨
    ∃ j < k, ∃ t c, (choice s j).present t ∧ T j t c ≠ U 0

def Bounds (k : ℕ) (s : ℕ → Choice) (f g : ℕ → ℝ)
    (v : Fin 3 → ℝ) (x : ℕ → Table) : Prop :=
  ∀ U T, Proper k s U T → 2 ≤ cut k s f g v x U T

/-- Zero padding at k for g and nonnegativity on the triangle links
are the only additional conditions needed in the lower-bound proof. -/
def Feasible (k : ℕ) (s : ℕ → Choice) (f g : ℕ → ℝ)
    (v : Fin 3 → ℝ) (x : ℕ → Table) : Prop :=
  Bounds k s f g v x ∧ g k = 0 ∧
  ∀ j < k, ∀ t, (choice s j).present t → ∀ c, 0 ≤ weights v x j t c

def flat (b : Bool) : Color := fun _ _ => b

@[simp] theorem inside_flat (a : Choice) (X : Table) (b : Bool) :
    inside a X (flat b) = 0 := by simp [inside,flat]

@[simp] theorem branch_flat (a : Choice) (u b : Bool) :
    branchFree a u (flat b) = bit u b := by simp [branchFree,flat]

variable {k : ℕ} {s : ℕ → Choice} {f g : ℕ → ℝ} {v : Fin 3 → ℝ} {x : ℕ → Table}

/-- The lift of a leaf singleton. -/
def onlyLeaf (r : ℕ) : Leaves := fun i => decide (i = r+1)

theorem leaf_rows (hr : Feasible k s f g v x) (r : ℕ) (hrk : r < k) :
    1 ≤ f r + (f (r+1)+g (r+1)) := by
  let U := onlyLeaf r
  let T : Colors := fun _ => flat false
  have hc := hr.1 U T (.inl ⟨r+1,by omega,by simp [U,onlyLeaf]⟩)
  have hb (i : ℕ) : bit (fromSpine U T i) (toSpine k U T i) = 0 := by
    have hne : k ≠ r := by omega
    simp [fromSpine,toSpine,U,onlyLeaf,hne,T,flat]
  have hf (i : ℕ) : val (f i) (U i) (U (i+1)) =
      (if r = i then f i else 0) + (if r+1 = i then f i else 0) := by
    by_cases h : r = i
    · simp [U,onlyLeaf,← h,val,bit]
    by_cases h' : r+1 = i
    · simp [U,onlyLeaf,← h',val,bit]
    simp [U,onlyLeaf,val,bit,h,h',Ne.symm h,Ne.symm h']
  have hg (i : ℕ) : val (g i) (U i) (target k s U T i) =
      (if r+1 = i then g i else 0) := by
    have hne : k ≠ r := by omega
    by_cases h : r+1 = i
    · subst i; simp [U,onlyLeaf,T,flat,target,hne,val,bit]
    · simp [U,onlyLeaf,T,flat,target,hne,h,Ne.symm h,val,bit]
  have ht (i : ℕ) : (branchFree (choice s i) (U (i+1)) (T i) : ℝ) +
        inside (choice s i) (weights v x i) (T i) = if r = i then 1 else 0 := by
    by_cases h : r = i
    · subst i; simp [T,U,onlyLeaf,bit]
    · simp [T,U,onlyLeaf,bit,h,Ne.symm h]
  unfold cut at hc
  simp only [hb,hf,hg,ht,Nat.cast_zero,sum_const_zero,sum_add_distrib,sum_ite_eq,mem_range] at hc
  by_cases hn : r+1 < k
  · rw [ite_eq_left (by omega : r < k+1),ite_eq_left (by omega : r+1 < k+1),
        ite_eq_left hn,ite_eq_left hrk] at hc
    linarith
  · have hh : r+1=k := by omega
    rw [ite_eq_left (by omega : r < k+1),ite_eq_left (by omega : r+1 < k+1),
        ite_eq_right hn,ite_eq_left hrk] at hc
    rw [hh,hr.2.1,← hh]
    linarith


def initial (r : ℕ) (b : Bool) : Leaves := fun i => if i ≤ r then b else false
def prefixColor (r : ℕ) (b : Bool) : Colors := fun i => flat (initial r b (i+1))

theorem prefix_f (k r : ℕ) (hrk : r ≤ k) (b : Bool) (f : ℕ → ℝ) :
    (∑ i ∈ range (k+1), val (f i) (initial r b i) (initial r b (i+1))) =
      val (f r) b false := by
  rw [sum_eq_single_of_mem r (mem_range.mpr (by omega))]
  · simp [initial]
  intro i _ hi
  by_cases h : i < r
  · simp [initial,h.le,show i+1 ≤ r by omega]
  · simp [initial,show ¬i ≤ r by omega,show ¬i+1 ≤ r by omega]

theorem path_row (hr : Feasible k s f g v x) (r : ℕ) (hrk : r ≤ k) :
    1 ≤ (if r=0 then 0 else g (r-1)) + (f r + g r) := by
  let U := initial r true
  let T := prefixColor r true
  have hc := hr.1 U T (.inl ⟨k+1,le_rfl,by simp [U,initial,show ¬k+1 ≤ r by omega]⟩)
  have he (i : ℕ) : fromSpine U T i = U i := by
    unfold fromSpine T prefixColor
    split
    · next hi => rw [hi]
    · next hi => simp [flat,U,Nat.sub_add_cancel (by omega : 1 ≤ i)]
  have he' (i : ℕ) : toSpine k U T i = U (i+1) := by
    unfold toSpine
    split
    · next hi => rw [hi]
    · rfl
  have hb (i : ℕ) : (bit (fromSpine U T i) (toSpine k U T i) : ℝ) =
      if r=i then 1 else 0 := by
    rw [he,he']
    rcases lt_trichotomy i r with h|h|h
    · simp [U,initial,h.le,show i+1 ≤ r by omega,Ne.symm h.ne]
    · subst i; simp [U,initial,bit]
    · simp [U,initial,show ¬i ≤ r by omega,show ¬i+1 ≤ r by omega,h.ne]
  have hg (i : ℕ) : val (g i) (U i) (target k s U T i) =
      (if r=i then g i else 0) + (if r=i+1 then g i else 0) := by
    have hh : target k s U T i = U (i+2) := by
      unfold target
      split
      · next h => rw [← h]
      · rfl
    rw [hh]
    by_cases h : r=i
    · subst r; simp [U,initial,val,bit]
    by_cases h' : r=i+1
    · subst r; simp [U,initial,val,bit]
    by_cases h'' : i ≤ r
    · simp [U,initial,h'',show i+2 ≤ r by omega,h,h']
    · simp [U,initial,h'',show ¬i+2 ≤ r by omega,h,h']
  have ht (i : ℕ) : (branchFree (choice s i) (U (i+1)) (T i) : ℝ) +
        inside (choice s i) (weights v x i) (T i) = 0 := by
    simp [T,U,prefixColor]
  have hf := prefix_f k r hrk true f
  change (∑ i ∈ range (k+1), val (f i) (U i) (U (i+1))) = _ at hf
  have hprev : (∑ i ∈ range k, if r=i+1 then g i else 0) = if r=0 then 0 else g (r-1) := by
    cases r with
    | zero => simp
    | succ r => simp [show r < k by omega]
  unfold cut at hc
  simp only [hb,hf,hg,ht,sum_const_zero,sum_add_distrib,hprev,sum_ite_eq,mem_range] at hc
  rw [ite_eq_left (by omega : r < k+1),val] at hc
  simp only [show bit true false = 1 by rfl,Nat.cast_one,mul_one] at hc
  by_cases hn : r < k
  · rw [ite_eq_left hn] at hc
    linarith
  · rw [ite_eq_right hn] at hc
    have hgk : g r = 0 := by rw [show r=k by omega,hr.2.1]
    linarith

theorem caterpillar (hr : Feasible k s f g v x) : CaterpillarRows k f g := by
  refine ⟨hr.2.1,by simpa using path_row hr 0 (Nat.zero_le _),fun i hi => ?_⟩
  exact ⟨leaf_rows hr i hi,by simpa using path_row hr (i+1) hi⟩

end MAP.Attachment.Expanded
