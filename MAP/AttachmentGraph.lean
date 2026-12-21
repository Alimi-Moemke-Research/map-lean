/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.AttachmentFull
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum

/-!
# The expanded attachment family as labelled networks

The dependent index of a triangle excludes the two arm slots exactly
at sites where the pendant gadget has been removed. The three extra
free edges of each retained arm pair have indices 0, 1, 2.
-/

@[expose] public section
namespace MAP.Attachment.Graph

open Expanded

abbrev Slots (s : ℕ → Choice) (j : ℕ) := {t : Fin 3 // (choice s j).present t}
abbrev Tri (k : ℕ) (s : ℕ → Choice) := Σ i : Fin k, Slots s i.val
abbrev Arms (k : ℕ) (s : ℕ → Choice) := {i : Fin k // ¬ (choice s i.val).drop}
abbrev Vertex (k : ℕ) (s : ℕ → Choice) := Fin (k+2) ⊕ (Tri k s × Fin 3)
abbrev Free (k : ℕ) (s : ℕ → Choice) := Fin (k+1) ⊕ Fin k ⊕ (Arms k s × Fin 3)
abbrev Paid (k : ℕ) (s : ℕ → Choice) := Fin (k+1) ⊕ Fin k ⊕ (Tri k s × Fin 3)

variable {k : ℕ} {s : ℕ → Choice}

abbrev spine (s : ℕ → Choice) (i : Fin k) : Tri k s :=
  ⟨i,⟨0,by simp [Choice.present]⟩⟩

abbrev arm (i : Arms k s) (t : Fin 3) : Tri k s :=
  ⟨i.val,⟨t,by simp [Choice.present,i.property]⟩⟩

abbrev leaf (i : Fin (k+2)) : Vertex k s := .inl i
abbrev corner (r : Tri k s) (c : Fin 3) : Vertex k s := .inr (r,c)

def left (s : ℕ → Choice) (i : Fin (k+1)) : Vertex k s :=
  if h : i.val = 0 then leaf 0 else corner (spine s ⟨i.val-1,by omega⟩) 2

def right (s : ℕ → Choice) (i : Fin (k+1)) : Vertex k s :=
  if h : i.val = k then leaf (Fin.last (k+1)) else corner (spine s ⟨i.val,by omega⟩) 1

def lower (s : ℕ → Choice) (i : Fin k) : Vertex k s :=
  if h : (choice s i.val).drop then corner (spine s i) 0
  else corner (arm ⟨i,h⟩ 1) 0

def upper (i : Arms k s) (c : Fin 3) : Vertex k s :=
  if c = 0 then corner (spine s i.val) 0 else corner (arm i 1) c

theorem slot_present (a : Choice) : a.present a.slot := by
  cases a <;> simp [Choice.present,Choice.slot,Choice.drop]

def receive (s : ℕ → Choice) (i : Fin k) : Vertex k s :=
  if h : i.val+1 = k then leaf (Fin.last (k+1)) else
  corner ⟨⟨i.val+1,by omega⟩,⟨(s (i.val+1)).slot,by
    simp [choice,slot_present]⟩⟩ (s (i.val+1)).port

def free : Free k s → Sym2 (Vertex k s)
  | .inl i => s(left s i,right s i)
  | .inr (.inl i) => s(leaf i.castSucc.succ,lower s i)
  | .inr (.inr (i,c)) => s(corner (arm i 2) c,upper i c)

def paid : Paid k s → Sym2 (Vertex k s)
  | .inl i => s(leaf i.castSucc,leaf i.succ)
  | .inr (.inl i) => s(leaf i.castSucc.castSucc,receive s i)
  | .inr (.inr (r,c)) => s(corner r (c+1),corner r (c+2))

theorem free_loopless (e : Free k s) : ¬ (free e).IsDiag := by
  rcases e with i | i | ⟨i,c⟩
  · rw [free,Sym2.mk_isDiag_iff,left,right]
    split <;> split <;> simp [leaf,corner,Fin.ext_iff]
  · rw [free,Sym2.mk_isDiag_iff,lower]
    split <;> exact Sum.inl_ne_inr
  · rw [free,Sym2.mk_isDiag_iff,upper]
    have hn (t : Fin 3) (ht : t ≠ 2) : (arm i 2 : Tri k s) ≠ arm i t :=
      fun h => ht (congrArg (fun r : Tri k s => r.2.val) h.symm)
    split
    · exact fun h => hn 0 (by decide) (congrArg Prod.fst (Sum.inr.inj h))
    · exact fun h => hn 1 (by decide) (congrArg Prod.fst (Sum.inr.inj h))

theorem paid_loopless (e : Paid k s) : ¬ (paid e).IsDiag := by
  rcases e with i | i | ⟨r,c⟩
  · simp [paid,Sym2.mk_isDiag_iff,leaf,Fin.ext_iff]
  · rw [paid,Sym2.mk_isDiag_iff,receive]
    split
    · exact fun he => (show i.val ≠ k+1 by omega) (congrArg Fin.val (Sum.inl.inj he))
    · exact Sum.inl_ne_inr
  · have hn : ∀ i : Fin 3, i + 1 ≠ i + 2 := by decide
    simp [paid,Sym2.mk_isDiag_iff,corner,hn]

def network (k : ℕ) (s : ℕ → Choice) : Network (Vertex k s) (Free k s) (Paid k s) :=
  ⟨free,paid,free_loopless,paid_loopless⟩

end MAP.Attachment.Graph
