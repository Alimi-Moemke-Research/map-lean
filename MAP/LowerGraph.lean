/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Spec

/-!
# The matching instances in Section 7

We retain the indices of the leaves and original links. In the spine
summand an index i denotes the triangle at v_{i+1}. In either arm
summand an index j denotes the triangle at A_{j+2} or B_{j+2}.

Corner zero faces the pendant leaf at A and the spine at B. On the
spine it faces the pendant branch. Corners one and two are left and
right, respectively. Triangle edges are indexed by the opposite corner.
-/

@[expose] public section
namespace MAP.Lower

abbrev Triangle (k : ℕ) := Fin k ⊕ Fin (k-1) ⊕ Fin (k-1)
abbrev Vertex (k : ℕ) := Fin (k+2) ⊕ (Triangle k × Fin 3)
abbrev Original (k : ℕ) := Fin (k+1) ⊕ Fin k
abbrev Paid (k : ℕ) := Original k ⊕ (Triangle k × Fin 3)
abbrev Free (k : ℕ) := Fin (k+1) ⊕ Fin k ⊕ Fin (k-1) ⊕ (Fin (k-1) × Bool)

variable {k : ℕ}

abbrev spine (i : Fin k) : Triangle k := .inl i
abbrev armA (j : Fin (k-1)) : Triangle k := .inr (.inl j)
abbrev armB (j : Fin (k-1)) : Triangle k := .inr (.inr j)
abbrev leaf (i : Fin (k+2)) : Vertex k := .inl i
abbrev corner (T : Triangle k) (c : Fin 3) : Vertex k := .inr (T,c)

abbrev path (i : Fin (k+1)) : Free k := .inl i
abbrev pendant (i : Fin k) : Free k := .inr (.inl i)
abbrev stem (j : Fin (k-1)) : Free k := .inr (.inr (.inl j))
abbrev bridge (j : Fin (k-1)) (b : Bool) : Free k := .inr (.inr (.inr (j,b)))

abbrev f (i : Fin (k+1)) : Paid k := .inl (.inl i)
abbrev g (i : Fin k) : Paid k := .inl (.inr i)
abbrev tri (T : Triangle k) (c : Fin 3) : Paid k := .inr (T,c)

/-- Ends of the free path edge between indices i and i+1. -/
def pathLeft (i : Fin (k+1)) : Vertex k :=
  if h : i.val = 0 then leaf 0 else corner (spine ⟨i.val-1,by omega⟩) 2

def pathRight (i : Fin (k+1)) : Vertex k :=
  if h : i.val < k then corner (spine ⟨i.val,h⟩) 1 else leaf (Fin.last (k+1))

/-- The non-leaf endpoint of the pendant edge at u_{i+1}. -/
def pendantEnd (i : Fin k) : Vertex k :=
  if h : i.val = 0 then corner (spine i) 0 else corner (armA ⟨i.val-1,by omega⟩) 0

/-- Only the last g-link still ends at a leaf. -/
def gEnd (i : Fin k) : Vertex k :=
  if h : i.val < k-1 then corner (armA ⟨i.val,h⟩) 0 else leaf (Fin.last (k+1))

abbrev bridgeCorner (b : Bool) : Fin 3 := if b then 2 else 1

def free : Free k → Sym2 (Vertex k)
  | .inl i => s(pathLeft i,pathRight i)
  | .inr (.inl i) => s(leaf i.castSucc.succ,pendantEnd i)
  | .inr (.inr (.inl j)) => s(corner (spine ⟨j.val+1,by omega⟩) 0,corner (armB j) 0)
  | .inr (.inr (.inr (j,b))) => s(corner (armA j) (bridgeCorner b),corner (armB j) (bridgeCorner b))

def paid : Paid k → Sym2 (Vertex k)
  | .inl (.inl i) => s(leaf i.castSucc,leaf i.succ)
  | .inl (.inr i) => s(leaf i.castSucc.castSucc,gEnd i)
  | .inr (T,c) => s(corner T (c+1),corner T (c+2))

theorem free_loopless (e : Free k) : ¬ (free e).IsDiag := by
  rcases e with i | i | j | ⟨j,b⟩
  · rw [free,Sym2.mk_isDiag_iff,pathLeft,pathRight]
    split <;> split <;> simp [leaf,corner,spine,Fin.ext_iff]
  · rw [free,Sym2.mk_isDiag_iff,pendantEnd]
    split <;> exact Sum.inl_ne_inr
  · simp [free,Sym2.mk_isDiag_iff,corner,spine,armB]
  · simp [free,Sym2.mk_isDiag_iff,corner,armA,armB]

theorem paid_loopless (e : Paid k) : ¬ (paid e).IsDiag := by
  rcases e with (i | i) | ⟨T,c⟩
  · simp [paid,Sym2.mk_isDiag_iff,leaf,Fin.ext_iff]
  · rw [paid,Sym2.mk_isDiag_iff,gEnd]
    split
    · exact Sum.inl_ne_inr
    · exact fun he => (show i.val ≠ k+1 by omega) (congrArg Fin.val (Sum.inl.inj he))
  · have hn : ∀ i : Fin 3, i + 1 ≠ i + 2 := by decide
    simp [paid,Sym2.mk_isDiag_iff,corner,hn]

def network (k : ℕ) : Network (Vertex k) (Free k) (Paid k) :=
  ⟨free,paid,free_loopless,paid_loopless⟩

@[simp] theorem network_free (k : ℕ) : (network k).free = free := rfl
@[simp] theorem network_paid (k : ℕ) : (network k).paid = paid := rfl

end MAP.Lower
