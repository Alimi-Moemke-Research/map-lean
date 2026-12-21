/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.LowerConnected
public import MAP.LowerSimple
public import MAP.LowerRows
import Mathlib.Tactic.Tauto

/-!
# Moving the minority corner of the only split triangle

Toggling the corner changes an empty free cut into a singleton. The
new shore leaves every triangle intact. The only original link that
could start crossing is a g-link ending at corner zero of an A triangle.
In that case the new shore isolates the corresponding pendant leaf, up
to complementation. That leaf is not an endpoint of this g-link.
-/

@[expose] public section
namespace MAP.Lower

open Finset Cslib.Multigraph

variable {k : ℕ}

/-- On the free edges, toggling one vertex has the same effect as
isolating it when the initial cut has no free edge. -/
theorem toggle_free (S : Finset (Vertex k)) (hfree : edgeCut free S = ∅) (v : Vertex k) :
    edgeCut free (symmDiff S {v}) = {owner v} := by
  apply Finset.coe_injective
  rw [coe_edgeCut_eq_toGraph_edgeCut,coe_symmDiff,Graph.edgeCut_symmDiff,
    ← coe_edgeCut_eq_toGraph_edgeCut,← coe_edgeCut_eq_toGraph_edgeCut,
    hfree,singleton_free_owner]
  simp

/-- All corners of the toggled triangle now have the majority value. -/
theorem toggle_unsplit (S : Finset (Vertex k)) (T : Triangle k) (c : Fin 3)
    (hminor : ∀ U d e, (U,d) ≠ (T,c) → (U,e) ≠ (T,c) →
      (corner U d ∈ S ↔ corner U e ∈ S))
    (h1 : ¬ (corner T c ∈ S ↔ corner T (c+1) ∈ S)) :
    Unsplit (symmDiff S {corner T c}) := by
  have he (d : Fin 3) : corner T d ∈ symmDiff S {corner T c} ↔ corner T (c+1) ∈ S := by
    by_cases h : d = c
    · subst d
      simp only [mem_symmDiff,mem_singleton_self]
      tauto
    have hn : ∀ i : Fin 3, i+1 ≠ i := by decide
    have hd := hminor T d (c+1) (by simp [h]) (by simp [hn c])
    simpa [mem_symmDiff,corner,h] using hd
  intro U d
  by_cases hu : U = T
  · subst U
    exact (he d).trans (he 0).symm
  have hd := hminor U d 0 (by simp [hu]) (by simp [hu])
  simpa [mem_symmDiff,corner,hu] using hd

private theorem g_not_crossing {R : Finset (Vertex k)} (hu : Unsplit R)
    (T : Triangle k) (c : Fin 3) (hr : edgeCut free R = {owner (corner T c)})
    (i : Fin k) (he : gEnd i = corner T c) : g i ∉ edgeCut paid R := by
  unfold gEnd at he
  split at he
  next h =>
    let j : Fin k := ⟨i.val + 1,by omega⟩
    let B : Finset (Vertex k) := {leaf j.castSucc.succ}
    have hB : Unsplit B := by intro U d; simp [B,corner,leaf]
    have hcut : edgeCut free R = edgeCut free B := by
      rw [hr,← he,leaf_free j]
      rfl
    have hg : g i ∉ edgeCut paid B := by
      rw [leaf_paid j,mem_insert,g_mem_rowLinks]
      simp [g,f,j]
      omega
    rcases hu.eq_or_compl hB hcut with heq | heq
    · rwa [heq]
    · rwa [heq,edgeCut_compl]
  next => exact False.elim (Sum.inl_ne_inr he)

private theorem paid_avoids {R : Finset (Vertex k)} (hu : Unsplit R)
    (T : Triangle k) (c : Fin 3) (hr : edgeCut free R = {owner (corner T c)})
    {e : Paid k} (he : e ∈ edgeCut paid R) : corner T c ∉ paid e := by
  rcases e with (i | i) | ⟨U,d⟩
  · simp [paid,corner,leaf]
  · rw [paid,Sym2.mem_iff]
    exact not_or.mpr ⟨Sum.inr_ne_inl,fun h => g_not_crossing hu T c hr i h.symm he⟩
  · have hd := (hu U (d+1)).trans (hu U (d+2)).symm
    rw [mem_edgeCut] at he
    simp only [paid,Sym2.eq_iff,mem_compl] at he
    rcases he with ⟨_,hx,_,hy,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact False.elim (hy (hd.mp hx))
    · exact False.elim (hy (hd.mpr hx))

/-- The new paid cut uses only labels already crossing S. -/
theorem toggle_paid_subset (S : Finset (Vertex k)) (hfree : edgeCut free S = ∅)
    (T : Triangle k) (c : Fin 3) (hu : Unsplit (symmDiff S {corner T c})) :
    edgeCut paid (symmDiff S {corner T c}) ⊆ edgeCut paid S := by
  intro e he
  have hn := paid_avoids hu T c (toggle_free S hfree _) he
  obtain ⟨x,hx,y,hy,hxy⟩ := mem_edgeCut.mp he
  rw [hxy,Sym2.mem_iff] at hn
  obtain ⟨hnx,hny⟩ := not_or.mp hn
  rw [mem_compl] at hy
  exact mem_edgeCut.mpr ⟨x,by simpa [mem_symmDiff,Ne.symm hnx] using hx,
    y,mem_compl.mpr (by simpa [mem_symmDiff,Ne.symm hny] using hy),hxy⟩

/-- Move a minority corner to obtain a shore that keeps every triangle
intact, crosses one free edge and introduces no new paid crossing. -/
theorem toggle_corner (S : Finset (Vertex k)) (hfree : edgeCut free S = ∅)
    (T : Triangle k) (c : Fin 3)
    (hminor : ∀ U d e, (U,d) ≠ (T,c) → (U,e) ≠ (T,c) →
      (corner U d ∈ S ↔ corner U e ∈ S))
    (h1 : ¬ (corner T c ∈ S ↔ corner T (c+1) ∈ S)) :
    ∃ R : Finset (Vertex k), Unsplit R ∧ (edgeCut free R).card = 1 ∧
      edgeCut paid R ⊆ edgeCut paid S := by
  have hu := toggle_unsplit S T c hminor h1
  exact ⟨_,hu,by rw [toggle_free S hfree,card_singleton],toggle_paid_subset S hfree T c hu⟩

/-- The form used with a minority corner of the unique split triangle. -/
theorem toggle_split (S : Finset (Vertex k)) (hfree : edgeCut free S = ∅)
    (T : Triangle k) (c : Fin 3)
    (h1 : ¬ (corner T c ∈ S ↔ corner T (c+1) ∈ S))
    (h2 : ¬ (corner T c ∈ S ↔ corner T (c+2) ∈ S))
    (hrest : ∀ U, U ≠ T → ∀ d, corner U d ∈ S ↔ corner U 0 ∈ S) :
    ∃ R : Finset (Vertex k), Unsplit R ∧ (edgeCut free R).card = 1 ∧
      edgeCut paid R ⊆ edgeCut paid S := by
  refine toggle_corner S hfree T c ?_ h1
  intro U d e hd he
  by_cases hu : U = T
  · subst U
    have choices : ∀ i j : Fin 3, i ≠ j → i = j+1 ∨ i = j+2 := by decide
    have same (i : Fin 3) (hi : (T,i) ≠ (T,c)) :
        corner T i ∈ S ↔ corner T (c+1) ∈ S := by
      rcases choices i c (fun h => hi (h ▸ rfl)) with rfl | rfl
      · exact Iff.rfl
      · tauto
    exact (same d hd).trans (same e he).symm
  exact (hrest U hu d).trans (hrest U hu e).symm

end MAP.Lower
