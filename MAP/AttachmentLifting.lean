/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.AttachmentArcs
public import MAP.AttachmentArm

/-!
# Lifting a cut through the spine triangle

A site receives the previous right corner l, the pendant leaf u, and
the source g of its possible incoming link. Its right corner is also
the input to the next site. We keep this color between adjacent sites.
-/

@[expose] public section
namespace MAP.Attachment.Expanded
open Reduced

def midA : Choice → Fin 3
  | .arm false c => c
  | _ => 0
def midB : Choice → Fin 3
  | .arm true c => c
  | _ => 0

def middle (a : Choice) : Bool := midA a != 0 || midB a != 0

def center (a : Choice) (t : Color) : Bool :=
  if pendant a then t 0 2 else t 0 0

def joint (a : Choice) (u : Bool) (t : Color) : Bool :=
  junction (midA a) (midB a) u (t 1) (t 2)

def arm (a : Choice) (u g : Bool) (t : Color) : ℕ :=
  if a.drop then bit u (t 0 0) else
  fullArm (midA a) (midB a) (t 0 0) u g (t 1) (t 2)

def spineBuy (a : Choice) (l g : Bool) (x : Panel) : ℕ :=
  bit l (x 1) +
  (if pendant a then bit (x 1) (x 2) + bit g (x 0)
   else if right a then bit (x 1) (x 0) + bit g (x 2)
   else bit (x 1) (x 0) + bit (x 2) (x 0))

def paidSite (a : Choice) (l u g : Bool) (t : Color) : ℕ :=
  spineBuy a l g (t 0) + arm a u g t

def down (a : Choice) (b g : Bool) : Bool := if pendant a then g else b
def out (a : Choice) (b g : Bool) : Bool := if right a then g else b

def smallSite (a : Choice) (l u g : Bool) (t : Color) : ℕ :=
  let b := center a t
  let z := joint a u t
  bit l b + bit (out a b g) (t 0 2) + bit (down a b g) z +
    bit z u + (if middle a then bit g z else 0)

theorem local_arm (a : Choice) (u g : Bool) (t : Color) :
    let z := joint a u t
    bit (t 0 0) z + bit z u + (if middle a then bit g z else 0) ≤ arm a u g t ∧
    (t 0 0 = u → (middle a → g = u) → arm a u g t < 2 →
      ∀ i : Fin 3, i ≠ 0 → a.present i → monochrome u (t i)) := by
  dsimp only
  by_cases hd : a.drop
  · have hh : midA a = 0 ∧ midB a = 0 := by
      cases a <;> simp_all [Choice.drop,midA,midB]
    simp [arm,hd,middle,joint,junction,hh.1,hh.2,Choice.present]
    simp [bit,eq_comm]
  have hc : midA a = 0 ∨ midB a = 0 := by
    rcases a with ⟨d,c⟩|⟨d,c⟩ <;> cases d <;> simp [midA,midB]
  obtain ⟨hl,hr⟩ := arm_valid hc (t 0 0) u g (t 1) (t 2)
  have he : middle a = true ↔ midA a ≠ 0 ∨ midB a ≠ 0 := by simp [middle]
  simp only [arm,ite_eq_right hd,joint,he]
  refine ⟨hl,?_⟩
  intro h0 h1 h2 i hi _
  rcases hr h0 h1 h2 with ⟨ha,hb⟩
  rcases (show i=1 ∨ i=2 by omega) with rfl|rfl <;> assumption

theorem bit_tri (a b c : Bool) : bit a c ≤ bit a b + bit b c := by
  cases a <;> cases b <;> cases c <;> decide

theorem bit_symm (a b : Bool) : bit a b = bit b a := by
  cases a <;> cases b <;> decide

theorem spine_bound (a : Choice) (l u g : Bool) (t : Color) :
    smallSite a l u g t ≤ paidSite a l u g t := by
  have ha := (local_arm a u g t).1
  unfold smallSite paidSite center spineBuy out down
  dsimp only
  by_cases hp : pendant a
  · have hr : ¬right a := by simp [pendant] at hp; simp [right,hp.2]
    simp only [hp,ite_true,ite_eq_right hr,bit_self]
    have h1 := bit_tri l (t 0 1) (t 0 2)
    have h2 := bit_tri g (t 0 0) (joint a u t)
    omega
  by_cases hr : right a <;> simp [hp,hr]
  · have := bit_tri l (t 0 1) (t 0 0)
    omega
  · rw [bit_symm (t 0 0) (t 0 2)]
    have := bit_tri l (t 0 1) (t 0 0)
    omega

theorem bit_forced {a b : Bool} (h : bit a b + bit b a < 2) : a = b := by
  cases a <;> cases b <;> first | rfl | contradiction

/-- A nontrivial internal cut that disappears in the reduction already
has two crossings in the original site. -/
theorem inside_forced (a : Choice) (u : Bool) (t : Color)
    (hc : center a t = u) (ho : t 0 2 = u)
    (h : paidSite a u u u t < 2) :
    ∀ i, a.present i → monochrome u (t i) := by
  have hb := (local_arm a u u t).1
  have h0 : t 0 0 = u := by
    by_cases hp : pendant a
    · simp only [paidSite,spineBuy,hp,ite_true] at h
      have ht := bit_tri (t 0 0) (joint a u t) u
      apply bit_forced
      omega
    simpa [center,hp] using hc
  have h1 : t 0 1 = u := by
    apply bit_forced
    simp only [paidSite,spineBuy,h0,ho] at h
    split at h
    · omega
    · split at h <;> omega
  intro i hi
  by_cases hn : i = 0
  · subst i; intro c
    rcases (show c=0 ∨ c=1 ∨ c=2 by omega) with rfl|rfl|rfl <;> assumption
  exact (local_arm a u u t).2 h0 (fun _ => rfl) (by unfold paidSite at h; omega) i hn hi

end MAP.Attachment.Expanded
