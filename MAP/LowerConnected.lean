/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.LowerGraph
import Mathlib.Tactic.Tauto

/-!
# Cuts that leave every triangle intact

After each triangle has been identified, the free edges connect the
whole graph. Two shores giving the same free cut therefore agree up
to complementation. The two free bridges of each arm always cross
together, while its stem alone separates the whole arm.
-/

@[expose] public section
namespace MAP.Lower

open Finset Cslib.Multigraph

variable {k : ℕ} {S R : Finset (Vertex k)}

/-- Every triangle lies on just one side of the cut. -/
def Unsplit (S : Finset (Vertex k)) : Prop :=
  ∀ (T : Triangle k) (c : Fin 3), corner T c ∈ S ↔ corner T 0 ∈ S

private theorem cut_ne {I : Type} [Fintype I] (ends : I → Sym2 (Vertex k))
    (S : Finset (Vertex k)) (e : I) {a b : Vertex k} (hab : ends e = s(a,b)) :
    e ∈ edgeCut ends S ↔ ¬ (a ∈ S ↔ b ∈ S) := by
  simp only [mem_edgeCut,hab,Sym2.eq_iff,mem_compl]
  constructor
  · rintro ⟨x,hx,y,hy,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ h
    · exact hy (h.mp hx)
    · exact hy (h.mpr hx)
  · intro hn
    by_cases ha : a ∈ S
    · exact ⟨a,ha,b,fun hb => hn (iff_of_true ha hb),.inl ⟨rfl,rfl⟩⟩
    · exact ⟨b,by tauto,a,ha,.inr ⟨rfl,rfl⟩⟩

private theorem pathRight_castSucc (i : Fin k) :
    pathRight i.castSucc = corner (spine i) 1 := by
  simp [pathRight,i.isLt]

private theorem pathLeft_succ (i : Fin k) :
    pathLeft i.succ = corner (spine i) 2 := by
  simp [pathLeft]

/-- Membership propagates along the spine, then along each stem and
bridge, and finally along the pendants. -/
private theorem Unsplit.constant (hS : Unsplit S) (hcut : edgeCut free S = ∅)
    (v : Vertex k) : v ∈ S ↔ leaf 0 ∈ S := by
  have edge (e : Free k) {a b : Vertex k} (he : free e = s(a,b)) : a ∈ S ↔ b ∈ S :=
    not_not.mp (mt (cut_ne _ S e he).mpr (by simp [hcut]))
  have hpath (i : Fin (k+1)) : pathLeft i ∈ S ↔ pathRight i ∈ S := edge (path i) rfl
  have left (i : Fin (k+1)) : pathLeft i ∈ S ↔ leaf 0 ∈ S := by
    induction i using Fin.induction with
    | zero => simp [pathLeft]
    | succ i ih =>
      have he := hpath i.castSucc
      rw [pathRight_castSucc,hS] at he
      rw [pathLeft_succ,hS]
      exact he.symm.trans ih
  have right (i : Fin (k+1)) := (hpath i).symm.trans (left i)
  have hs (i : Fin k) : corner (spine i) 0 ∈ S ↔ leaf 0 ∈ S := by
    have he := right i.castSucc
    rwa [pathRight_castSucc,hS] at he
  have hb (j : Fin (k-1)) : corner (armB j) 0 ∈ S ↔ leaf 0 ∈ S := by
    have he : corner (spine ⟨j.val+1,by omega⟩) 0 ∈ S ↔ corner (armB j) 0 ∈ S :=
      edge (stem j) rfl
    exact he.symm.trans (hs _)
  have ha (j : Fin (k-1)) : corner (armA j) 0 ∈ S ↔ leaf 0 ∈ S := by
    have he : corner (armA j) 1 ∈ S ↔ corner (armB j) 1 ∈ S := edge (bridge j false) rfl
    rw [hS,hS (armB j)] at he
    exact he.trans (hb j)
  rcases v with i | ⟨T,c⟩
  · by_cases hi : i.val = 0
    · have he : i = 0 := Fin.ext hi
      rw [he]
    by_cases ht : i.val = k + 1
    · have he : i = Fin.last (k+1) := Fin.ext ht
      rw [he]
      simpa [pathRight] using right (Fin.last k)
    let j : Fin k := ⟨i.val-1,by omega⟩
    have he : i = j.castSucc.succ := Fin.ext (by simp [j]; omega)
    rw [he]
    have hp : leaf j.castSucc.succ ∈ S ↔ pendantEnd j ∈ S := edge (pendant j) rfl
    refine hp.trans ?_
    unfold pendantEnd
    split
    · exact hs _
    · exact ha _
  · change corner T c ∈ S ↔ _
    rw [hS]
    rcases T with i | j | j
    · exact hs i
    · exact ha j
    · exact hb j

theorem Unsplit.empty_or_univ (hS : Unsplit S) (hcut : edgeCut free S = ∅) :
    S = ∅ ∨ S = univ := by
  by_cases h : leaf 0 ∈ S
  · exact .inr (eq_univ_of_forall (fun v => (hS.constant hcut v).mpr h))
  · exact .inl (eq_empty_iff_forall_notMem.mpr (fun v => mt (hS.constant hcut v).mp h))

/-- The symmetric difference has no crossing free edge. -/
theorem Unsplit.eq_or_compl (hS : Unsplit S) (hR : Unsplit R)
    (hcut : edgeCut free S = edgeCut free R) : S = R ∨ S = Rᶜ := by
  let D := (S \ R) ∪ (R \ S)
  have mem (v) : v ∈ D ↔ ¬ (v ∈ S ↔ v ∈ R) := by simp only [D,mem_union,mem_sdiff]; tauto
  have hd : Unsplit D := by
    intro T c
    rw [mem,mem,hS T c,hR T c]
  have hc : edgeCut free D = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e
    obtain ⟨a,b,he⟩ : ∃ a b, free e = s(a,b) := by
      obtain ⟨a,b⟩ := free e
      exact ⟨a,b,rfl⟩
    have heq : e ∈ edgeCut free S ↔ e ∈ edgeCut free R := by rw [hcut]
    rw [cut_ne free S e he,cut_ne free R e he] at heq
    rw [cut_ne free D e he,mem,mem]
    tauto
  rcases hd.empty_or_univ hc with h | h
  · left
    ext v
    exact not_not.mp (mt (mem v).mpr (by simp [h]))
  · right
    ext v
    have hv := (mem v).mp (h.symm ▸ mem_univ v)
    rw [mem_compl]
    tauto

theorem Unsplit.ne_bridge (hS : Unsplit S) (j : Fin (k-1)) (b : Bool) :
    edgeCut free S ≠ {bridge j b} := by
  have he (t : Bool) : bridge j t ∈ edgeCut free S ↔
      ¬ (corner (armA j) 0 ∈ S ↔ corner (armB j) 0 ∈ S) := by
    rw [cut_ne free S (bridge j t) (a := corner (armA j) (bridgeCorner t))
      (b := corner (armB j) (bridgeCorner t)) rfl,hS,hS (armB j)]
  intro h
  have hb := (he (!b)).mpr ((he b).mp (h.symm ▸ mem_singleton_self _))
  rw [h,mem_singleton] at hb
  cases b <;> simp [bridge] at hb

/-- The two triangles of arm j together with their pendant leaf. -/
def armShore (j : Fin (k-1)) : Finset (Vertex k) :=
  univ.filter fun v => v = leaf ⟨j.val+2,by omega⟩ ∨
    ∃ c : Fin 3, v = corner (armA j) c ∨ v = corner (armB j) c

@[simp] theorem leaf_mem_armShore (i : Fin (k+2)) (j : Fin (k-1)) :
    leaf i ∈ armShore j ↔ i.val = j.val + 2 := by
  simp [armShore,leaf,corner,Fin.ext_iff]

@[simp] theorem corner_mem_armShore (T : Triangle k) (c : Fin 3) (j : Fin (k-1)) :
    corner T c ∈ armShore j ↔ T = armA j ∨ T = armB j := by
  simp [armShore,leaf,corner,exists_or]

theorem arm_unsplit (j : Fin (k-1)) : Unsplit (armShore j) := by
  intro T c
  simp

/-- Precisely the stem leaves the arm in the free graph. -/
theorem arm_free (j : Fin (k-1)) : edgeCut free (armShore j) = {stem j} := by
  ext e
  rcases e with i | i | i | ⟨i,b⟩
  · rw [cut_ne free _ _ (a := pathLeft i) (b := pathRight i) rfl]
    unfold pathLeft pathRight
    split <;> split <;> simp [spine,armA,armB,stem] <;> omega
  · rw [cut_ne free _ _ (a := leaf i.castSucc.succ) (b := pendantEnd i) rfl]
    unfold pendantEnd
    split <;> simp [spine,armA,armB,stem,Fin.ext_iff] <;> omega
  · rw [cut_ne free _ _ (a := corner (spine ⟨i.val+1,by omega⟩) 0)
      (b := corner (armB i) 0) rfl]
    simp [spine,armA,armB,stem]
  · rw [cut_ne free _ _ (a := corner (armA i) (bridgeCorner b))
      (b := corner (armB i) (bridgeCorner b)) rfl]
    simp [armA,armB,stem]

/-- Every paid link touching the pendant leaf leaves its whole arm.
For a g-link ending at an A triangle, its leaf index differs by two
from the pendant index of that triangle. -/
theorem leaf_paid_subset_arm (j : Fin (k-1)) :
    edgeCut paid ({leaf ⟨j.val+2,by omega⟩} : Finset (Vertex k)) ⊆
      edgeCut paid (armShore j) := by
  intro e he
  rcases e with (i | i) | ⟨T,c⟩
  · rw [cut_ne paid _ _ (a := leaf i.castSucc) (b := leaf i.succ) rfl] at he ⊢
    simpa only [leaf_mem_armShore,mem_singleton,leaf,Sum.inl.injEq,Fin.ext_iff] using he
  · rw [cut_ne paid _ _ (a := leaf i.castSucc.castSucc) (b := gEnd i) rfl] at he ⊢
    unfold gEnd at he ⊢
    split at he <;> split <;> try contradiction
    · simp [leaf,corner,Fin.ext_iff] at he
      simp [armA,armB,Fin.ext_iff]
      omega
    · simp [leaf,Fin.ext_iff] at he
      simp
      omega
  · rw [cut_ne paid _ _ (a := corner T (c+1)) (b := corner T (c+2)) rfl] at he
    simp [corner,leaf] at he

end MAP.Lower
