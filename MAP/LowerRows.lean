/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.LowerGraph
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Lifting the caterpillar rows to the matching instance

Each path cut keeps all triangles at a common spine position together.
The pendant cuts isolate the original leaves. We compute both sets of
crossing labels in the expanded network before applying the cut bounds.
-/

@[expose] public section
namespace MAP.Lower

open Finset Cslib.Multigraph Cslib.WeightedCut

variable {k : ℕ}

/-- The spine position of a triangle, before the pendant substitutions. -/
def triangleLevel : Triangle k → ℕ
  | .inl i => i.val + 1
  | .inr (.inl j) | .inr (.inr j) => j.val + 2

/-- The original index of a leaf or of the attachment of its branch. -/
def level : Vertex k → ℕ
  | .inl i => i.val
  | .inr (T,_) => triangleLevel T

@[simp] theorem level_leaf (i : Fin (k+2)) : level (leaf i) = i.val := rfl

@[simp] theorem level_corner (T : Triangle k) (c : Fin 3) :
    level (corner T c) = triangleLevel T := rfl

@[simp] theorem level_pathLeft (i : Fin (k+1)) : level (pathLeft i) = i.val := by
  rw [pathLeft]
  split <;> simp [triangleLevel] <;> omega

@[simp] theorem level_pathRight (i : Fin (k+1)) : level (pathRight i) = i.val + 1 := by
  rw [pathRight]
  split <;> simp [triangleLevel]
  omega

@[simp] theorem level_pendantEnd (i : Fin k) : level (pendantEnd i) = i.val + 1 := by
  rw [pendantEnd]
  split <;> simp [triangleLevel]
  omega

@[simp] theorem level_gEnd (i : Fin k) : level (gEnd i) = i.val + 2 := by
  rw [gEnd]
  split <;> simp [triangleLevel]
  omega

/-- The lift of the path prefix through index i. -/
def pathShore (i : Fin (k+1)) : Finset (Vertex k) :=
  univ.filter fun v => level v ≤ i.val

@[simp] theorem mem_pathShore {i : Fin (k+1)} {v : Vertex k} :
    v ∈ pathShore i ↔ level v ≤ i.val := by
  simp [pathShore]

theorem path_nontrivial (i : Fin (k+1)) : IsNonTrivialCut (pathShore i) := by
  refine ⟨⟨pathLeft i,by simp⟩,fun h => ?_⟩
  have he : pathRight i ∈ pathShore i := h.symm ▸ mem_univ _
  simp at he

theorem leaf_nontrivial (i : Fin k) : IsNonTrivialCut ({leaf i.castSucc.succ} : Finset (Vertex k)) := by
  refine ⟨singleton_nonempty _,fun h => ?_⟩
  have he : leaf 0 ∈ ({leaf i.castSucc.succ} : Finset (Vertex k)) := h.symm ▸ mem_univ _
  simp [leaf,Fin.ext_iff] at he

private theorem cut_pair {I : Type} [Fintype I] (ends : I → Sym2 (Vertex k))
    (S : Finset (Vertex k)) {e : I} {a b : Vertex k} (hab : ends e = s(a,b)) :
    e ∈ edgeCut ends S ↔ (a ∈ S ∧ b ∉ S) ∨ (b ∈ S ∧ a ∉ S) := by
  simp only [mem_edgeCut,hab,Sym2.eq_iff,mem_compl]
  constructor
  · rintro ⟨v,hv,u,hu,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact .inl ⟨hv,hu⟩
    · exact .inr ⟨hv,hu⟩
  · rintro (⟨ha,hb⟩ | ⟨hb,ha⟩)
    · exact ⟨a,ha,b,hb,.inl ⟨rfl,rfl⟩⟩
    · exact ⟨b,hb,a,ha,.inr ⟨rfl,rfl⟩⟩

/-- Each path cut has exactly its own free path label. -/
theorem path_free (i : Fin (k+1)) : edgeCut free (pathShore i) = {path i} := by
  ext e
  rcases e with j | j | j | ⟨j,b⟩
  · rw [cut_pair free _ (a := pathLeft j) (b := pathRight j) rfl]
    simp [path,Fin.ext_iff]
    omega
  · rw [cut_pair free _ (a := leaf j.castSucc.succ) (b := pendantEnd j) rfl]
    simp [path]
  · rw [cut_pair free _ (a := corner (spine ⟨j.val+1,by omega⟩) 0) (b := corner (armB j) 0) rfl]
    simp [path,triangleLevel]
    omega
  · rw [cut_pair free _ (a := corner (armA j) (bridgeCorner b))
      (b := corner (armB j) (bridgeCorner b)) rfl]
    simp [path,triangleLevel]

/-- The nonterminal leaves have one free pendant incidence each. -/
theorem leaf_free (i : Fin k) :
    edgeCut free ({leaf i.castSucc.succ} : Finset (Vertex k)) = {pendant i} := by
  ext e
  rcases e with j | j | j | ⟨j,b⟩
  · rw [cut_pair free _ (a := pathLeft j) (b := pathRight j) rfl]
    unfold pathLeft pathRight
    split <;> split <;> simp [pendant,leaf,corner,Fin.ext_iff] <;> omega
  · rw [cut_pair free _ (a := leaf j.castSucc.succ) (b := pendantEnd j) rfl]
    unfold pendantEnd
    split <;> simp [pendant,leaf,corner,Fin.ext_iff]
  · rw [cut_pair free _ (a := corner (spine ⟨j.val+1,by omega⟩) 0) (b := corner (armB j) 0) rfl]
    simp [pendant,leaf,corner]
  · rw [cut_pair free _ (a := corner (armA j) (bridgeCorner b))
      (b := corner (armB j) (bridgeCorner b)) rfl]
    simp [pendant,leaf,corner]

/-- The original links starting at index i. There is no g-link at k. -/
def rowLinks (i : Fin (k+1)) : Finset (Paid k) :=
  insert (f i) (if h : i.val < k then {g ⟨i.val,h⟩} else ∅)

@[simp] theorem f_mem_rowLinks {i j : Fin (k+1)} : f j ∈ rowLinks i ↔ j = i := by
  unfold rowLinks
  split <;> simp [f,g]

@[simp] theorem g_mem_rowLinks {i : Fin (k+1)} {j : Fin k} :
    g j ∈ rowLinks i ↔ j.val = i.val := by
  unfold rowLinks
  split <;> simp [f,g,Fin.ext_iff]
  omega

@[simp] theorem tri_notMem_rowLinks {i : Fin (k+1)} {T : Triangle k} {c : Fin 3} :
    tri T c ∉ rowLinks i := by
  unfold rowLinks
  split <;> simp [tri,f,g]

theorem f_mem_path {i j : Fin (k+1)} : f j ∈ edgeCut paid (pathShore i) ↔ j = i := by
  rw [cut_pair paid _ (a := leaf j.castSucc) (b := leaf j.succ) rfl]
  simp [Fin.ext_iff]
  omega

theorem g_mem_path {i : Fin (k+1)} {j : Fin k} :
    g j ∈ edgeCut paid (pathShore i) ↔ j.val = i.val ∨ j.val + 1 = i.val := by
  rw [cut_pair paid _ (a := leaf j.castSucc.castSucc) (b := gEnd j) rfl]
  simp
  omega

theorem tri_notMem_path {i : Fin (k+1)} {T : Triangle k} {c : Fin 3} :
    tri T c ∉ edgeCut paid (pathShore i) := by
  rw [cut_pair paid _ (a := corner T (c+1)) (b := corner T (c+2)) rfl]
  simp

/-- The first path cut gives the same row as the first leaf. -/
theorem path_paid_zero (k : ℕ) :
    edgeCut paid (pathShore (0 : Fin (k+1))) = rowLinks 0 := by
  ext e
  rcases e with (j | j) | ⟨T,c⟩
  · rw [f_mem_path,f_mem_rowLinks]
  · rw [g_mem_path,g_mem_rowLinks]
    simp
  · exact iff_of_false tri_notMem_path tri_notMem_rowLinks

/-- At position i+1, the preceding g-link also crosses the path cut. -/
theorem path_paid_succ (i : Fin k) :
    edgeCut paid (pathShore i.succ) = insert (g i) (rowLinks i.succ) := by
  ext e
  rcases e with (j | j) | ⟨T,c⟩
  · rw [f_mem_path,mem_insert,f_mem_rowLinks]
    simp [g]
  · rw [g_mem_path,mem_insert,g_mem_rowLinks]
    simp [g,Fin.ext_iff,or_comm]
  · rw [mem_insert]
    exact iff_of_false tri_notMem_path (not_or.mpr ⟨Sum.inr_ne_inl,tri_notMem_rowLinks⟩)

/-- At leaf i+1 the preceding f-link crosses instead. -/
theorem leaf_paid (i : Fin k) :
    edgeCut paid ({leaf i.castSucc.succ} : Finset (Vertex k)) =
      insert (f i.castSucc) (rowLinks i.succ) := by
  ext e
  rcases e with (j | j) | ⟨T,c⟩
  · rw [cut_pair paid _ (a := leaf j.castSucc) (b := leaf j.succ) rfl,
      mem_insert,f_mem_rowLinks]
    simp [leaf,f,Fin.ext_iff]
    omega
  · rw [cut_pair paid _ (a := leaf j.castSucc.castSucc) (b := gEnd j) rfl,
      mem_insert,g_mem_rowLinks]
    unfold gEnd
    split <;> simp [leaf,corner,f,Fin.ext_iff]
    omega
  · rw [cut_pair paid _ (a := corner T (c+1)) (b := corner T (c+2)) rfl,mem_insert]
    simp [leaf,corner,f,tri_notMem_rowLinks]

/-- Extend the f and g sequences by zero beyond their label ranges. -/
def xF (x : Paid k → ℝ) (i : ℕ) : ℝ :=
  if h : i < k+1 then x (f ⟨i,h⟩) else 0

def xG (x : Paid k → ℝ) (i : ℕ) : ℝ :=
  if h : i < k then x (g ⟨i,h⟩) else 0

@[simp] theorem xF_val (x : Paid k → ℝ) (i : Fin (k+1)) : xF x i.val = x (f i) := by
  simp [xF,i.isLt]

@[simp] theorem xG_val (x : Paid k → ℝ) (i : Fin k) : xG x i.val = x (g i) := by
  simp [xG,i.isLt]

theorem sum_rowLinks (x : Paid k → ℝ) (i : Fin (k+1)) :
    ∑ e ∈ rowLinks i, x e = xF x i.val + xG x i.val := by
  rw [rowLinks,xF_val,xG]
  split <;> simp [f,g]

theorem sum_path_zero (x : Paid k → ℝ) :
    ∑ e ∈ edgeCut paid (pathShore (0 : Fin (k+1))), x e = xF x 0 + xG x 0 := by
  rw [path_paid_zero,sum_rowLinks]
  rfl

theorem sum_path_succ (x : Paid k → ℝ) (i : Fin k) :
    ∑ e ∈ edgeCut paid (pathShore i.succ), x e =
      xG x i.val + (xF x (i.val+1) + xG x (i.val+1)) := by
  have hn : g i ∉ rowLinks i.succ := by simp
  rw [path_paid_succ,sum_insert hn,sum_rowLinks,xG_val]
  rfl

theorem sum_leaf (x : Paid k → ℝ) (i : Fin k) :
    ∑ e ∈ edgeCut paid ({leaf i.castSucc.succ} : Finset (Vertex k)), x e =
      xF x i.val + (xF x (i.val+1) + xG x (i.val+1)) := by
  have hn : f i.castSucc ∉ rowLinks i.succ := by simp [Fin.ext_iff]
  rw [leaf_paid,sum_insert hn,sum_rowLinks,← xF_val x i.castSucc]
  rfl

/-- The two row families are equivalent to unit paid mass on all
lifted path and pendant cuts, including the boundary indices. -/
theorem caterpillar_rows_iff (x : Paid k → ℝ) :
    (1 ≤ xF x 0 + xG x 0 ∧
      ∀ i < k, 1 ≤ xF x i + (xF x (i+1) + xG x (i+1)) ∧
        1 ≤ xG x i + (xF x (i+1) + xG x (i+1))) ↔
    (∀ i : Fin (k+1), 1 ≤ ∑ e ∈ edgeCut paid (pathShore i), x e) ∧
      (∀ i : Fin k, 1 ≤ ∑ e ∈ edgeCut paid ({leaf i.castSucc.succ} : Finset (Vertex k)), x e) := by
  constructor
  · rintro ⟨h0,h⟩
    constructor
    · intro i
      cases i using Fin.cases with
      | zero => rwa [sum_path_zero]
      | succ j =>
        rw [sum_path_succ]
        exact (h _ j.isLt).2
    · intro i
      rw [sum_leaf]
      exact (h _ i.isLt).1
  · rintro ⟨hp,hl⟩
    refine ⟨by rw [← sum_path_zero]; exact hp 0,?_⟩
    intro i hi
    let j : Fin k := ⟨i,hi⟩
    exact ⟨(sum_leaf x j) ▸ hl j,(sum_path_succ x j) ▸ hp j.succ⟩

/-- Necessity of the caterpillar rows on the expanded matching network.
Each of the displayed shores cuts precisely one free label, so no
nonnegativity or upper bound on the link weights is needed here. -/
theorem caterpillar_rows {x : Paid k → ℝ} (hx : (network k).CutBounds x) :
    1 ≤ xF x 0 + xG x 0 ∧
      ∀ i < k, 1 ≤ xF x i + (xF x (i+1) + xG x (i+1)) ∧
        1 ≤ xG x i + (xF x (i+1) + xG x (i+1)) := by
  apply (caterpillar_rows_iff x).mpr
  constructor
  · intro i
    have h := hx _ (path_nontrivial i)
    rw [network_free,network_paid,path_free,card_singleton,Nat.cast_one] at h
    linarith only [h]
  · intro i
    have h := hx _ (leaf_nontrivial i)
    rw [network_free,network_paid,leaf_free,card_singleton,Nat.cast_one] at h
    linarith only [h]

end MAP.Lower
