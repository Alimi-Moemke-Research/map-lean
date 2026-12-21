/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.SharpHitBlocks
public import MAP.MarkedCuts
public import MAP.SparseChargeCount
public import MAP.SparseCuts
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# The strengthened hitting bound for sparse support

Use the full chain-disjointness conclusion of the laminar cover.
A boundary block is occupied by only one mark, including for nested
shores. Return the actual vertices of the singleton marks so that
the endpoint charge can use exactly these exceptions.
-/

@[expose] public section
noncomputable section
namespace MAP.Sparse

open Finset MAP.Laminar

variable {V F E : Type} [Fintype F] [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : Network V F E} {x : E → ℝ} {t : ℝ} {A : Finset E}

private theorem disjoint_sources {M : Finset (Finset V)} (hl : IsLaminar M)
    (hd : ∀ S ∈ M, ∀ T ∈ M, T ⊂ S → Disjoint (boundary G x t S) (boundary G x t T)) :
    (M : Set (Finset V)).PairwiseDisjoint (sourceBlocks G x t) := by
  intro S hs T ht hne
  rcases hl S hs T ht with h | h | h
  · refine disjoint_left.mpr fun b hb hb' => ?_
    obtain ⟨v,hv⟩ := G.blockVertices_nonempty b
    exact disjoint_left.mp h ((mem_sourceBlocks.mp hb).1 hv) ((mem_sourceBlocks.mp hb').1 hv)
  · exact (sources_disjoint_nested h (hd T ht S hs
      (Finset.ssubset_iff_subset_ne.mpr ⟨h,hne⟩))).symm
  · exact sources_disjoint_nested h (hd S hs T ht
      (Finset.ssubset_iff_subset_ne.mpr ⟨h,hne.symm⟩))

theorem sharp_marked_bound (hi : G.IsInstance) (hx : G.LPFeasible x) (ht : 0 < t)
    (ht' : t ≤ 1 / 4) {M : Finset (Finset V)} (hl : IsLaminar M)
    (hm : ∀ S ∈ M, Designated G x t A S)
    (hd : ∀ S ∈ M, ∀ T ∈ M, T ⊂ S → Disjoint (boundary G x t S) (boundary G x t T)) :
    ∃ J : Finset V, (∀ v ∈ J, Designated G x t A {v}) ∧
      (M.card : ℝ) ≤ (m G : ℝ) / 3 + 2 * J.card / 3 + 4 * excess G x / (3*t) := by
  classical
  let J := univ.filter fun v : V => ({v} : Finset V) ∈ M
  let K := J.image fun v => ({v} : Finset V)
  let e (b : G.Block) := ∑ v ∈ G.blockVertices b, G.excess x v
  have hk : K ⊆ M := by
    intro S hS
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hS
    exact (mem_filter.mp hv).2
  have hdis : ((univ : Finset G.Block) : Set G.Block).PairwiseDisjoint G.blockVertices :=
    fun _ _ _ _ h => G.disjoint_blockVertices hi.2.1 h
  have he : (∑ b, e b) ≤ 2 * excess G x := by
    unfold e
    rw [← sum_biUnion hdis,← sum_vertex_excess G x hi.2.1]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun v _ _ => G.excess_nonneg hi.1 hx.2 v)
  have hc : ∀ S ∈ M, 3 ≤ (sourceBlocks G x t S).card ∨ S ∈ K ∨
      ∃ b ∈ sourceBlocks G x t S, t < e b := by
    intro S hS
    rcases (hm S hS).source_charge hi hx ht' with h | ⟨v,rfl⟩ | h
    · exact .inl h
    · exact .inr (.inl (mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,hS⟩,rfl⟩))
    · exact .inr (.inr h)
  have hbound := MarkedCuts.count_marks univ M K (sourceBlocks G x t) e ht hk
    (fun _ _ => subset_univ _) (disjoint_sources hl hd)
    (fun S hS => (hm S hS).source_nonempty hi.2.1)
    (fun _ _ => sum_nonneg fun v _ => G.excess_nonneg hi.1 hx.2 v) he hc
  rw [card_univ,G.card_block hi.2.1] at hbound
  have hj : (K.card : ℝ) ≤ J.card := Nat.cast_le.mpr card_image_le
  refine ⟨J,fun v hv => hm _ (mem_filter.mp hv).2,?_⟩
  unfold m
  linarith only [hbound,hj]

/-- At threshold three the selected medium labels hit every designated
cut. The singleton marks returned in J can also be used for charging
the endpoints. -/
theorem sharp_hit_bound (hi : G.IsInstance) (hx : G.LPFeasible x) (ht : 0 < t)
    (ht' : t ≤ 1 / 4) (h3 : AtThree G x t A) :
    ∃ J : Finset V, (∀ v ∈ J, Designated G x t A {v}) ∧
      ∃ Z ⊆ medium x t, (∀ S, Designated G x t A S → (boundary G x t S ∩ Z).Nonempty) ∧
        (Z.card : ℝ) ≤ (m G : ℝ) / 3 + 2 * J.card / 3 + 4 * excess G x / (3*t) := by
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by have := hi.1; omega)
  have hl := h3.laminar r
  have hb (S) (hs : S ∈ shores G x t A r) : (boundary G x t S).Nonempty := by
    rw [← card_pos,(mem_shores.mp hs).1.2.2.1]
    decide
  obtain ⟨M,hm,Z,hz,hcover,hmem,hsep⟩ := Laminar.mark_cover_chains hl
    (fun _ hs => (mem_shores.mp hs).1.1.1) hb (fun _ _ _ _ _ _ => boundary_interval)
  obtain ⟨J,hJ,hbound⟩ := sharp_marked_bound hi hx ht ht' (hl.mono hm)
    (fun _ hs => (mem_shores.mp (hm hs)).1) hsep
  refine ⟨J,hJ,Z,?_,?_,by rwa [hz]⟩
  · intro e he
    obtain ⟨S,_,heS⟩ := hmem e he
    exact (mem_inter.mp heS).2
  · intro S hs
    rw [inter_comm]
    by_cases hr : r ∈ S
    · rw [← boundary_compl (S := S)]
      exact hcover Sᶜ (mem_shores.mpr ⟨hs.compl,fun h => mem_compl.mp h hr⟩)
    · exact hcover S (mem_shores.mpr ⟨hs,hr⟩)

end MAP.Sparse
