/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.LowerSimple
import Mathlib.Tactic.Linarith

/-!
# Triangle inequalities for the matching instances

All singleton cuts except the incoming-link corner of an A triangle
give the desired inequality directly. At that corner take the other
two A corners together with all three corners of the corresponding
B triangle. Its sole crossing free edge is the stem to the spine.
-/

@[expose] public section
namespace MAP.Lower

open Finset Cslib.Multigraph Cslib.WeightedCut

variable {k : ℕ}

private theorem crosses_iff {I : Type} [Fintype I] (ends : I → Sym2 (Vertex k))
    (S : Finset (Vertex k)) {e : I} {a b : Vertex k} (he : ends e = s(a,b)) :
    e ∈ edgeCut ends S ↔ ¬ (a ∈ S ↔ b ∈ S) := by
  simp only [mem_edgeCut,he,Sym2.eq_iff,mem_compl]
  constructor
  · rintro ⟨v,hv,u,hu,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ h
    · exact hu (h.mp hv)
    · exact hu (h.mpr hv)
  · intro hn
    by_cases ha : a ∈ S
    · exact ⟨a,ha,b,fun hb => hn (iff_of_true ha hb),.inl ⟨rfl,rfl⟩⟩
    · exact ⟨b,Classical.byContradiction fun hb => hn (iff_of_false ha hb),a,ha,.inr ⟨rfl,rfl⟩⟩

theorem tri_cut_iff (S : Finset (Vertex k)) (T : Triangle k) (c : Fin 3) :
    tri T c ∈ edgeCut paid S ↔ ¬ (corner T (c+1) ∈ S ↔ corner T (c+2) ∈ S) :=
  crosses_iff paid S rfl

/-- The two edges incident to a minority corner cross the cut, in
either orientation of the shore. -/
theorem triangle_crossings (S : Finset (Vertex k)) (T : Triangle k) (c : Fin 3)
    (h₁ : ¬ (corner T c ∈ S ↔ corner T (c+1) ∈ S))
    (h₂ : ¬ (corner T c ∈ S ↔ corner T (c+2) ∈ S)) :
    tri T (c+1) ∈ edgeCut paid S ∧ tri T (c+2) ∈ edgeCut paid S := by
  have he : ∀ i : Fin 3, i + 1 + 1 = i + 2 ∧ i + 1 + 2 = i ∧
      i + 2 + 1 = i ∧ i + 2 + 2 = i + 1 := by decide
  obtain ⟨a,b,d,e⟩ := he c
  rw [tri_cut_iff,tri_cut_iff,a,b,d,e]
  exact ⟨fun h => h₂ h.symm,h₁⟩

theorem tri_ne (T : Triangle k) (c : Fin 3) : tri T (c+1) ≠ tri T (c+2) := by
  have he : ∀ i : Fin 3, i + 1 ≠ i + 2 := by decide
  simp [tri,he]

/-- At every other corner, the incoming original links stay outside
the singleton cut. -/
theorem triangle_singleton_paid (T : Triangle k) (c : Fin 3)
    (ho : ∀ j, T = armA j → c ≠ 0) :
    edgeCut paid {corner T c} = {tri T (c+1),tri T (c+2)} := by
  ext e
  rcases e with (i|i)|⟨U,d⟩
  · rw [crosses_iff paid _ (a := leaf i.castSucc) (b := leaf i.succ) rfl]
    simp [corner,leaf,tri]
  · have hg : gEnd i ≠ corner T c := by
      rw [gEnd]
      split
      · intro he
        obtain ⟨he,hc⟩ := Prod.mk.inj (Sum.inr.inj he)
        exact ho _ he.symm hc.symm
      · exact Sum.inl_ne_inr
    rw [crosses_iff paid _ (a := leaf i.castSucc.castSucc) (b := gEnd i) rfl]
    simp [mem_singleton,hg,leaf,corner,tri]
  · have hidx : ∀ a b : Fin 3, (¬ (a+1=b ↔ a+2=b)) ↔ a = b+1 ∨ a = b+2 := by decide
    rw [crosses_iff paid _ (a := corner U (d+1)) (b := corner U (d+2)) rfl]
    by_cases h : U = T
    · subst U
      simp only [mem_singleton,corner,Sum.inr.injEq,Prod.mk.injEq,true_and,hidx,
        mem_insert,tri]
    · simp [corner,tri,h]

/-- The five-vertex shore for the incoming-link corner. -/
def armASplitShore (j : Fin (k-1)) : Finset (Vertex k) :=
  {corner (armA j) 1,corner (armA j) 2} ∪ univ.image (corner (armB j))

@[simp] theorem leaf_notMem_armASplitShore (j : Fin (k-1)) (i : Fin (k+2)) :
    leaf i ∉ armASplitShore j := by
  simp [armASplitShore,leaf,corner]

@[simp] theorem corner_mem_armASplitShore (j : Fin (k-1)) (T : Triangle k) (c : Fin 3) :
    corner T c ∈ armASplitShore j ↔ (T = armA j ∧ c ≠ 0) ∨ T = armB j := by
  have he : ∀ d : Fin 3, d ≠ 0 ↔ d = 1 ∨ d = 2 := by decide
  simp [armASplitShore,corner,he,eq_comm (a := armB j),and_or_left,or_assoc]

theorem armASplitShore_nontrivial (j : Fin (k-1)) : IsNonTrivialCut (armASplitShore j) := by
  refine ⟨⟨corner (armB j) 0,by simp⟩,fun h => ?_⟩
  exact leaf_notMem_armASplitShore j 0 (h.symm ▸ mem_univ _)

/-- Both bridges are internal to the shore or miss it, and only the
stem from the corresponding B triangle reaches the spine. -/
theorem armASplitShore_free (j : Fin (k-1)) : edgeCut free (armASplitShore j) = {stem j} := by
  ext e
  rcases e with i | i | i | ⟨i,b⟩
  · rw [crosses_iff free _ (a := pathLeft i) (b := pathRight i) rfl]
    rw [pathLeft,pathRight]
    split <;> split <;> simp [stem,spine,armA,armB]
  · rw [crosses_iff free _ (a := leaf i.castSucc.succ) (b := pendantEnd i) rfl]
    rw [pendantEnd]
    split <;> simp [stem,spine,armA,armB]
  · rw [crosses_iff free _ (a := corner (spine ⟨i.val+1,by omega⟩) 0)
      (b := corner (armB i) 0) rfl]
    simp [stem,spine,armA,armB]
  · rw [crosses_iff free _ (a := corner (armA i) (bridgeCorner b))
      (b := corner (armB i) (bridgeCorner b)) rfl]
    cases b <;> simp [stem,armA,armB,bridgeCorner]

/-- Every original link misses this shore, including the link ending
at the A corner omitted from it. -/
theorem armASplitShore_paid (j : Fin (k-1)) :
    edgeCut paid (armASplitShore j) = {tri (armA j) 1,tri (armA j) 2} := by
  ext e
  rcases e with (i|i)|⟨T,c⟩
  · rw [crosses_iff paid _ (a := leaf i.castSucc) (b := leaf i.succ) rfl]
    simp [tri]
  · rw [crosses_iff paid _ (a := leaf i.castSucc.castSucc) (b := gEnd i) rfl,gEnd]
    split <;> simp [tri,armA,armB]
  · rw [crosses_iff paid _ (a := corner T (c+1)) (b := corner T (c+2)) rfl]
    by_cases h : T = armA j
    · subst T
      have he : ∀ i : Fin 3, (¬ (i+1 ≠ 0 ↔ i+2 ≠ 0)) ↔ i = 1 ∨ i = 2 := by decide
      simp [tri,armA,armB,he]
    · simp [tri,h]

/-- The nontrivial shore for each of the three rows of a triangle. -/
def triangleShore (T : Triangle k) (c : Fin 3) : Finset (Vertex k) :=
  match T with
  | .inr (.inl j) => if c = 0 then armASplitShore j else {corner T c}
  | _ => {corner T c}

theorem triangleShore_eq_singleton (T : Triangle k) (c : Fin 3)
    (ho : ∀ j, T = armA j → c ≠ 0) :
    triangleShore T c = {corner T c} := by
  rcases T with i|j|j
  · rfl
  · exact ite_eq_right (ho j rfl)
  · rfl

theorem triangleShore_nontrivial (T : Triangle k) (c : Fin 3) :
    IsNonTrivialCut (triangleShore T c) := by
  by_cases ho : ∀ j, T = armA j → c ≠ 0
  · rw [triangleShore_eq_singleton T c ho]
    refine ⟨singleton_nonempty _,fun h => ?_⟩
    have hu : leaf 0 ∈ ({corner T c} : Finset (Vertex k)) := h.symm ▸ mem_univ _
    exact Sum.inl_ne_inr (mem_singleton.mp hu)
  · push Not at ho
    obtain ⟨j,rfl,rfl⟩ := ho
    exact armASplitShore_nontrivial j

theorem triangleShore_paid (T : Triangle k) (c : Fin 3) :
    edgeCut paid (triangleShore T c) = {tri T (c+1),tri T (c+2)} := by
  by_cases ho : ∀ j, T = armA j → c ≠ 0
  · rw [triangleShore_eq_singleton T c ho]
    exact triangle_singleton_paid T c ho
  · push Not at ho
    obtain ⟨j,rfl,rfl⟩ := ho
    exact armASplitShore_paid j

theorem triangleShore_free (T : Triangle k) (c : Fin 3) :
    (edgeCut free (triangleShore T c)).card = 1 := by
  by_cases ho : ∀ j, T = armA j → c ≠ 0
  · rw [triangleShore_eq_singleton T c ho,singleton_free_owner,card_singleton]
  · push Not at ho
    obtain ⟨j,rfl,rfl⟩ := ho
    change (edgeCut free (armASplitShore j)).card = 1
    rw [armASplitShore_free,card_singleton]

variable {x : Paid k → ℝ}

/-- The two paid edges incident to each corner have total weight at
least one, independently of the weights on the original links. -/
theorem triangle_rows (hx : (network k).CutBounds x) (T : Triangle k) (c : Fin 3) :
    1 ≤ x (tri T (c+1)) + x (tri T (c+2)) := by
  have h := hx _ (triangleShore_nontrivial T c)
  rw [network_free,triangleShore_free,Nat.cast_one,network_paid,triangleShore_paid,
    sum_pair (tri_ne T c)] at h
  linarith

theorem triangle_weight (hx : (network k).CutBounds x) (T : Triangle k) :
    (3 : ℝ) / 2 ≤ x (tri T 0) + x (tri T 1) + x (tri T 2) := by
  have h₀ : 1 ≤ x (tri T 1) + x (tri T 2) := triangle_rows hx T 0
  have h₁ : 1 ≤ x (tri T 2) + x (tri T 0) := triangle_rows hx T 1
  have h₂ : 1 ≤ x (tri T 0) + x (tri T 1) := triangle_rows hx T 2
  linarith

theorem triangle_weight_eq (hx : (network k).CutBounds x) (T : Triangle k) :
    x (tri T 0) + x (tri T 1) + x (tri T 2) = 3 / 2 ↔ ∀ c, x (tri T c) = 1 / 2 := by
  constructor
  · have h₀ : 1 ≤ x (tri T 1) + x (tri T 2) := triangle_rows hx T 0
    have h₁ : 1 ≤ x (tri T 2) + x (tri T 0) := triangle_rows hx T 1
    have h₂ : 1 ≤ x (tri T 0) + x (tri T 1) := triangle_rows hx T 2
    intro h c
    have hall : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    rcases hall c with rfl|rfl|rfl <;> linarith
  · intro h
    rw [h,h,h]
    linarith

theorem triangle_binary (hx : (network k).CutBounds x)
    (hb : ∀ e, x e = 0 ∨ x e = 1) (T : Triangle k) :
    2 ≤ x (tri T 0) + x (tri T 1) + x (tri T 2) := by
  have h := triangle_weight hx T
  rcases hb (tri T 0) with h₀|h₀ <;>
    rcases hb (tri T 1) with h₁|h₁ <;>
    rcases hb (tri T 2) with h₂|h₂ <;> linarith

/-- Every triangle that meets both sides has a minority corner. -/
theorem minority_corner (S : Finset (Vertex k)) (T : Triangle k)
    (h : ¬ ∀ c, corner T c ∈ S ↔ corner T 0 ∈ S) :
    ∃ c : Fin 3, (¬ (corner T c ∈ S ↔ corner T (c+1) ∈ S)) ∧
      (¬ (corner T c ∈ S ↔ corner T (c+2) ∈ S)) := by
  let C (c : Fin 3) := corner T c ∈ S
  by_cases h₁ : C 1 ↔ C 0
  · have h₂ : ¬ (C 2 ↔ C 0) := by
      intro he
      apply h
      intro i
      have hall : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
      rcases hall i with rfl|rfl|rfl
      · exact Iff.rfl
      · exact h₁
      · exact he
    exact ⟨2,h₂,fun h => h₂ (h.trans h₁)⟩
  by_cases h₂ : C 2 ↔ C 0
  · exact ⟨1,fun h => h₁ (h.trans h₂),h₁⟩
  exact ⟨0,fun h => h₁ h.symm,fun h => h₂ h.symm⟩

/-- Two distinct paid triangle edges cross any shore splitting the triangle. -/
theorem triangle_split_crossings (S : Finset (Vertex k)) (T : Triangle k)
    (h : ¬ ∀ c, corner T c ∈ S ↔ corner T 0 ∈ S) :
    ∃ c : Fin 3, tri T (c+1) ∈ edgeCut paid S ∧ tri T (c+2) ∈ edgeCut paid S := by
  obtain ⟨c,h₁,h₂⟩ := minority_corner S T h
  exact ⟨c,triangle_crossings S T c h₁ h₂⟩

end MAP.Lower
