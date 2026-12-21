/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.WeightedMatroidRows
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A nonzero perturbation for two systems of disjoint rows

Each system uses at most half as many rows as fractional columns. If
both attain this bound, summing the rows of either system yields the
same result on vectors vanishing on the integral columns.
-/

@[expose] public section
namespace MAP.Weighted.Rows
open Finset
variable {E : Type} [DecidableEq E] [Fintype E]

private def active (D : Finset E) (U : Finset (Finset E)) :=
  U.filter fun A => (A ∩ D).Nonempty

private theorem count (x : E → ℝ) (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1) (U : Finset (Finset E))
    (hs : Separate U) (hi : ∀ A ∈ U, IntegralMass x A) :
    2 * (active (fractional x) U).card ≤
      ((active (fractional x) U).biUnion id ∩ fractional x).card := by
  let T := active (fractional x) U
  have ht : (↑T : Set (Finset E)).PairwiseDisjoint (fun A => A ∩ fractional x) := by
    intro A hA B hB hn
    exact (hs A (mem_filter.mp hA).1 B (mem_filter.mp hB).1 hn).mono
      inter_subset_left inter_subset_left
  rw [biUnion_inter]
  change 2 * T.card ≤ (T.biUnion (fun A => A ∩ fractional x)).card
  rw [card_biUnion ht]
  have h := sum_le_sum (s := T) (fun A hA =>
    two x hx A (hi A (mem_filter.mp hA).1) (mem_filter.mp hA).2)
  simpa [Nat.mul_comm] using h

private theorem full_sum (D : Finset E) (U : Finset (Finset E))
    (hs : Separate U) (hc : D.card ≤ (U.biUnion id ∩ D).card)
    (d : E → ℝ) (hz : ∀ i ∈ Dᶜ, d i = 0) :
    (∑ A ∈ U, ∑ i ∈ A, d i) = ∑ i, d i := by
  have hd : (↑U : Set (Finset E)).PairwiseDisjoint id :=
    fun A hA B hB hn => hs A hA B hB hn
  have he := eq_of_subset_of_card_le inter_subset_right hc
  change (∑ A ∈ U, ∑ i ∈ id A, d i) = _
  rw [← sum_biUnion hd]
  refine sum_subset (subset_univ _) ?_
  intro e _ hn
  refine hz e (mem_compl.mpr fun h => ?_)
  exact hn (mem_inter.mp (show e ∈ U.biUnion id ∩ D by rwa [he])).1

private noncomputable def matrix (D : Finset E) (A B : Finset (Finset E)) :
    (E → ℝ) →ₗ[ℝ] (↥A ⊕ ↥B ⊕ ↥(Dᶜ) → ℝ) where
  toFun d := Sum.elim (fun a => ∑ i ∈ a.val, d i)
    (Sum.elim (fun b => ∑ i ∈ b.val, d i) (fun e => d e.val))
  map_add' x y := by
    funext j
    rcases j with a | b | i <;> simp [sum_add_distrib]
  map_smul' t x := by
    funext j
    rcases j with a | b | i <;> simp [mul_sum]

private theorem deficiency (D : Finset E) (hn : D.Nonempty)
    (A B : Finset (Finset E)) (ha : Separate A) (hb : Separate B)
    (hca : 2 * A.card ≤ (A.biUnion id ∩ D).card)
    (hcb : 2 * B.card ≤ (B.biUnion id ∩ D).card) :
    ¬ Function.Injective (matrix D A B) := by
  intro hi
  have h1 := card_le_card (show A.biUnion id ∩ D ⊆ D from inter_subset_right)
  have h2 := card_le_card (show B.biUnion id ∩ D ⊆ D from inter_subset_right)
  have h3 := LinearMap.finrank_le_finrank_of_injective hi
  have h4 := card_add_card_compl D
  simp only [Module.finrank_pi,Fintype.card_sum,Fintype.card_coe] at h3
  have eq : Module.finrank ℝ (E → ℝ) =
      Module.finrank ℝ (↥A ⊕ ↥B ⊕ ↥(Dᶜ) → ℝ) := by
    simp only [Module.finrank_pi,Fintype.card_sum,Fintype.card_coe]
    omega
  have hsur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mp hi
  obtain ⟨d,hd⟩ := hsur (Sum.elim (fun _ => 1) (fun _ => 0))
  have hz (e : E) (he : e ∈ Dᶜ) : d e = 0 :=
    congrFun hd (.inr (.inr ⟨e,he⟩))
  have hA (a : Finset E) (h : a ∈ A) : ∑ i ∈ a, d i = 1 :=
    congrFun hd (.inl ⟨a,h⟩)
  have hB (b : Finset E) (h : b ∈ B) : ∑ i ∈ b, d i = 0 :=
    congrFun hd (.inr (.inl ⟨b,h⟩))
  have heq := (full_sum D A ha (by omega) d hz).trans (full_sum D B hb (by omega) d hz).symm
  rw [sum_congr rfl hA,sum_congr rfl hB] at heq
  simp only [sum_const,nsmul_eq_mul,mul_one,mul_zero,Nat.cast_eq_zero] at heq
  have := card_pos.mpr hn
  omega

private theorem ann_all (U : Finset (Finset E)) (D : Finset E) (d : E → ℝ)
    (ha : Ann (active D U) d) (hz : ∀ i ∈ Dᶜ, d i = 0) : Ann U d := by
  intro A hA
  by_cases hn : (A ∩ D).Nonempty
  · exact ha A (mem_filter.mpr ⟨hA,hn⟩)
  exact sum_eq_zero fun e he => hz e (mem_compl.mpr fun h => hn ⟨e,mem_inter.mpr ⟨he,h⟩⟩)

theorem direction (x : E → ℝ) (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1)
    (hn : (fractional x).Nonempty) (U V : Finset (Finset E))
    (hu : Separate U) (hv : Separate V) (hui : ∀ A ∈ U, IntegralMass x A)
    (hvi : ∀ A ∈ V, IntegralMass x A) :
    ∃ d : E → ℝ, d ≠ 0 ∧ Ann U d ∧ Ann V d ∧ (∀ i ∈ (fractional x)ᶜ, d i = 0) := by
  let D := fractional x
  let A := active D U
  let B := active D V
  have ha : Separate A :=
    fun a h b k => hu a (mem_filter.mp h).1 b (mem_filter.mp k).1
  have hb : Separate B :=
    fun a h b k => hv a (mem_filter.mp h).1 b (mem_filter.mp k).1
  have h := deficiency D hn A B ha hb (count x hx U hu hui) (count x hx V hv hvi)
  unfold Function.Injective at h
  push Not at h
  obtain ⟨p,q,hpq,hne⟩ := h
  have hz : matrix D A B (p-q) = 0 := by rw [map_sub,hpq,sub_self]
  have he (i : E) (hi : i ∈ Dᶜ) : (p-q) i = 0 := congrFun hz (.inr (.inr ⟨i,hi⟩))
  exact ⟨p-q,sub_ne_zero.mpr hne,
    ann_all U D _ (fun a h => congrFun hz (.inl ⟨a,h⟩)) he,
    ann_all V D _ (fun b h => congrFun hz (.inr (.inl ⟨b,h⟩))) he,he⟩

end MAP.Weighted.Rows
