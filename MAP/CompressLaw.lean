/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.BasicPoint
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith

/-!
# Compressing distributions on sets of labels

Choose a basic point in the system specifying the total mass and
the marginals. Each equation uses two opposite inequalities, which
together contribute only one row to the span.
-/

@[expose] public section
namespace MAP.Weighted

open Finset MAP.BasicPoint Submodule

/-- Preserve all equations with a nonnegative vector whose positive
coordinates are spanned by the restricted rows. -/
theorem spanning_equations {I R : Type} [Fintype I] [Fintype R]
    (M : R → I → ℝ) (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∃ y : I → ℝ, (∀ i, 0 ≤ y i) ∧ (support y).card ≤ Fintype.card R ∧
      span ℝ (Set.range (fun r => restricted y (M r))) = ⊤ ∧
      ∀ r, (∑ i, M r i * y i) = ∑ i, M r i * x i := by
  classical
  let row : R ⊕ R → I → ℝ := Sum.elim M (fun r => -M r)
  let b := fun j => ∑ i, row j i * x i
  obtain ⟨y,hy,hs,_,hspan⟩ := exists_spanning_nonneg row b (fun _ => 0) x
    (fun _ => le_rfl) hx (fun _ => le_rfl)
  let T := univ.image fun r => restricted y (M r)
  have he : span ℝ (↑T : Set (↥(support y) → ℝ)) = ⊤ := by
    refine eq_top_iff.mpr ?_
    unfold Spans at hspan
    rw [← hspan]
    apply span_le.mpr
    rintro _ ⟨j,_,rfl⟩
    have mem (r : R) : restricted y (M r) ∈ span ℝ (↑T : Set (↥(support y) → ℝ)) :=
      subset_span (show restricted y (M r) ∈ T from mem_image_of_mem
        (fun k => restricted y (M k)) (mem_univ r))
    cases j with
    | inl r => exact mem r
    | inr r => exact neg_mem (mem r)
  have hcard : Module.finrank ℝ (span ℝ (↑T : Set (↥(support y) → ℝ))) ≤ T.card :=
    finrank_span_finset_le_card _
  rw [he,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at hcard
  refine ⟨y,hy,hcard.trans (card_image_le.trans (card_univ.le)),?_,?_⟩
  · simpa only [T,coe_image,coe_univ,Set.image_univ] using he
  intro r
  refine le_antisymm ?_ (hs (.inl r))
  have h := hs (.inr r)
  simpa [b,row,sum_neg_distrib] using h

/-- At most one more outcome than the number of labels suffices.
All retained outcomes already occurred in the original distribution. -/
theorem compress_law {I E : Type} [Fintype E] [DecidableEq E] (s : Finset I)
    (μ : I → ℝ) (L : I → Finset E) (hpos : ∀ i ∈ s, 0 < μ i) (htot : ∑ i ∈ s, μ i = 1) :
    ∃ (t : Finset I) (ν : I → ℝ), t ⊆ s ∧ t.card ≤ Fintype.card E + 1 ∧
      (∀ i ∈ t, 0 < ν i) ∧ (∑ i ∈ t, ν i) = 1 ∧
      ∀ e, (∑ i ∈ t, if e ∈ L i then ν i else 0) =
        ∑ i ∈ s, if e ∈ L i then μ i else 0 := by
  classical
  let M : Option E → ↥s → ℝ := fun r i =>
    match r with
    | none => 1
    | some e => if e ∈ L i.val then 1 else 0
  obtain ⟨y,hy,hcard,_,hrows⟩ := spanning_equations M (fun i => μ i.val)
    (fun i => (hpos _ i.property).le)
  let ν := fun i => if h : i ∈ s then y ⟨i,h⟩ else 0
  let emb : ↥s ↪ I := Function.Embedding.subtype (· ∈ s)
  let t := (support y).map emb
  have he (f : I → ℝ) : (∑ i ∈ t, f i * ν i) = ∑ j : ↥s, f j.val * y j := by
    rw [sum_map]
    have hs : ∀ j : ↥s, ν (emb j) = y j := fun j => dite_eq_left j.property
    simp_rw [hs]
    apply sum_subset (subset_univ _)
    intro i _ hi
    have hz := le_antisymm (le_of_not_gt (fun h => hi (mem_support.mpr h))) (hy i)
    simp [hz]
  refine ⟨t,ν,?_,?_,?_,?_,?_⟩
  · intro i hi
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    exact j.property
  · rw [card_map]
    rwa [Fintype.card_option] at hcard
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    exact (show ν (emb j) = y j from dite_eq_left j.property).symm ▸ (mem_support.mp hj)
  · have h := (he (fun _ => 1)).trans (hrows none)
    rw [← htot, ← sum_coe_sort s μ]
    simpa only [M,one_mul] using h
  · intro e
    have h := (he (fun i => if e ∈ L i then 1 else 0)).trans (hrows (some e))
    rw [← sum_coe_sort s (fun i => if e ∈ L i then μ i else 0)]
    simpa only [M,ite_mul,one_mul,zero_mul] using h

end MAP.Weighted
