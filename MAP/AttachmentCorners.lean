/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.AttachmentCuts
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cuts through a single triangle

In a lifted prefix, replace one site's colors by a prescribed pattern.
This includes the singleton shores, the two outer arm cuts and the
left-facing attachment cut.
-/

@[expose] public section
namespace MAP.Attachment.Expanded
open Finset MAP.Lower

variable {k : ℕ} {s : ℕ → Choice} {f g : ℕ → ℝ} {v : Fin 3 → ℝ} {x : ℕ → Table}

def patch (j : ℕ) (b : Bool) (m : Color) : Colors :=
  fun i => if i=j then m else prefixColor j b i

def exits (a : Choice) (b : Bool) (m : Color) : ℕ :=
  bit b (m 0 1) + bit (m 0 2) false + branchFree a false m

/-- All crossings except the triangle edges are local or leave leaf j. -/
theorem patch_cut (f g : ℕ → ℝ) (v : Fin 3 → ℝ) (x : ℕ → Table)
    {j : ℕ} (hj : j < k) {b : Bool} {m : Color}
    (hm : j ≠ 0 → m (s j).slot (s j).port = b) :
    cut k s f g v x (initial j b) (patch j b m) =
      (exits (choice s j) b m : ℝ) + val (f j + g j) b false +
        inside (choice s j) (weights v x j) m := by
  let U := initial j b
  let T := patch j b m
  have he (i : ℕ) : fromSpine U T i = if j+1=i then m 0 2 else U i := by
    unfold fromSpine
    by_cases h : i=0
    · simp [h]
    · simp only [ite_eq_right h,T,patch,prefixColor,U,Nat.sub_add_cancel (by omega : 1 ≤ i)]
      split <;> split <;> first | rfl | omega
  have he' (i : ℕ) : toSpine k U T i = if j=i then m 0 1 else U (i+1) := by
    unfold toSpine
    by_cases h : i=k
    · subst i; simp [hj.ne]
    · simp [h,T,patch,prefixColor,U,eq_comm]; split <;> rfl
  have hb (i : ℕ) : (bit (fromSpine U T i) (toSpine k U T i) : ℝ) =
      (if j=i then (bit b (m 0 1) : ℝ) else 0) +
      (if j+1=i then (bit (m 0 2) false : ℝ) else 0) := by
    rw [he,he']
    by_cases h : j=i
    · subst i; simp [U,initial]
    by_cases h' : j+1=i
    · subst i; simp [U,initial]
    by_cases hi : i ≤ j
    · simp [h,h',U,initial,hi,show i+1 ≤ j by omega]
    · simp [h,h',U,initial,hi,show ¬i+1 ≤ j by omega]
  have hg (i : ℕ) : val (g i) (U i) (target k s U T i) =
      if j=i then val (g i) b false else 0 := by
    by_cases h : i+1=j
    · have heq : target k s U T i = b := by
        simp only [target,h,ite_eq_right hj.ne,T,patch,ite_true,hm (by omega)]
      rw [heq]
      simp [U,initial,show i ≤ j by omega,show j≠i by omega]
    have heq : target k s U T i = U (i+2) := by
      unfold target
      split
      · next h' => rw [← h']
      · simp [T,patch,h,U,prefixColor,flat]
    rw [heq]
    by_cases h' : j=i
    · subst i; simp [U,initial]
    by_cases hi : i ≤ j
    · simp [h',U,initial,hi,show i+2 ≤ j by omega]
    · simp [h',U,initial,hi,show ¬i+2 ≤ j by omega]
  have ht (i : ℕ) : (branchFree (choice s i) (U (i+1)) (T i) : ℝ) +
      inside (choice s i) (weights v x i) (T i) =
      if j=i then ((branchFree (choice s j) false m : ℝ) +
        inside (choice s j) (weights v x j) m) else 0 := by
    by_cases h : j=i
    · subst i; simp [U,initial,T,patch]
    · simp [T,patch,h,Ne.symm h,prefixColor,U]
  have hf := prefix_f k j hj.le b f
  change (∑ i ∈ range (k+1), val (f i) (U i) (U (i+1))) = _ at hf
  change cut k s f g v x U T = _
  unfold cut
  simp only [hb,hf,hg,ht,sum_add_distrib,sum_ite_eq,mem_range,
    ite_eq_left (show j < k+1 by omega),ite_eq_left (show j+1 < k+1 by omega),ite_eq_left hj]
  unfold exits val
  push_cast
  ring


/-- The mask singles out one corner, except that an outer arm receiving
a link uses the other two corners and the entire opposite triangle. -/
def mask (a : Choice) (incoming : Bool) (t c : Fin 3) : Color :=
  if incoming && a.slot == t && a.port == c && t != 0 && c == 0 then
    fun r q => r != 0 && (r != t || q != 0)
  else fun r q => r == t && q == c

def leftTest (a : Choice) (incoming : Bool) (t c : Fin 3) : Bool :=
  incoming && a.left && t == 0 && c == 1

def skip (a : Choice) (incoming : Bool) (t c : Fin 3) : Bool :=
  incoming && a.save && a.slot == t && a.port == c

def separates (m : Color) (t c : Fin 3) : Prop :=
  ∀ r e : Fin 3, bit (m r (e+1)) (m r (e+2)) =
    if r=t ∧ c≠e then 1 else 0

def test (a : Choice) (incoming : Bool) (t c : Fin 3) : Prop :=
  let m := mask a incoming t c
  let b := leftTest a incoming t c
  a.present t → ¬ skip a incoming t c →
    (incoming → m a.slot a.port = b) ∧
    exits a b m = (if b then 0 else 1) ∧
    separates m t c ∧
    ∃ d : Fin 3, m t d ≠ b

instance testDec (a : Choice) (incoming : Bool) (t c : Fin 3) :
    Decidable (test a incoming t c) := by unfold test separates; infer_instance

set_option maxHeartbeats 1400000 in
theorem test_valid (a : Choice) (incoming : Bool) (t c : Fin 3) :
    test a incoming t c := by
  rcases a with ⟨d,q⟩|⟨d,q⟩
  · exact (by decide : ∀ d q b t c, test (.spine d q) b t c) d q incoming t c
  · exact (by decide : ∀ d q b t c, test (.arm d q) b t c) d q incoming t c

end MAP.Attachment.Expanded
