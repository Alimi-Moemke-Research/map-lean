/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.LaminarBasisCore
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Finset.Max

/-!
# Uncrossing a basis of tight rows

Maximize the size of an independent laminar subfamily. If it fails to
span, choose a row outside its span crossing as few members as possible.
Uncrossing with one such member gives two rows with fewer crossings.
Both lie in the span, contradicting the row sum identity.
-/

@[expose] public section
namespace MAP.Laminar

open Finset Submodule

variable {V E : Type} [DecidableEq V] {A B C : Finset V}
    {L T : Finset (Finset V)} {row : Finset V → E → ℝ}

/-- Uncrossing preserves compatibility with any shore compatible with
both original shores. -/
private theorem compatible_uncross
    (hab : ¬ (Disjoint A B ∨ A ⊆ B ∨ B ⊆ A))
    (hac : Disjoint A C ∨ A ⊆ C ∨ C ⊆ A)
    (hbc : Disjoint B C ∨ B ⊆ C ∨ C ⊆ B) :
    (Disjoint (A ∩ B) C ∨ A ∩ B ⊆ C ∨ C ⊆ A ∩ B) ∧
    (Disjoint (A ∪ B) C ∨ A ∪ B ⊆ C ∨ C ⊆ A ∪ B) := by
  rcases hac with ha | ha | ha <;> rcases hbc with hb | hb | hb
  · exact ⟨.inl (ha.mono_left inter_subset_left),.inl (disjoint_union_left.mpr ⟨ha,hb⟩)⟩
  · exact (hab (.inl (ha.mono_right hb))).elim
  · exact ⟨.inl (ha.mono_left inter_subset_left),.inr (.inr (hb.trans subset_union_right))⟩
  · exact (hab (.inl (hb.symm.mono_left ha))).elim
  · exact ⟨.inr (.inl (inter_subset_left.trans ha)),.inr (.inl (union_subset ha hb))⟩
  · exact (hab (.inr (.inl (ha.trans hb)))).elim
  · exact ⟨.inl (hb.mono_left inter_subset_right),.inr (.inr (ha.trans subset_union_left))⟩
  · exact (hab (.inr (.inr (hb.trans ha)))).elim
  · exact ⟨.inr (.inr (subset_inter ha hb)),.inr (.inr (ha.trans subset_union_left))⟩

private def crossings (L : Finset (Finset V)) (A : Finset V) : Finset (Finset V) :=
  L.filter fun B => ¬ (Disjoint A B ∨ A ⊆ B ∨ B ⊆ A)

/-- The chosen crossing disappears for each new shore, and no new
crossing with the laminar family can arise. -/
private theorem fewer_crossings (hl : IsLaminar L) (hb : B ∈ crossings L A) :
    (crossings L (A ∩ B)).card < (crossings L A).card ∧
    (crossings L (A ∪ B)).card < (crossings L A).card := by
  obtain ⟨hbL,hab⟩ := mem_filter.mp hb
  constructor
  · apply card_lt_card
    refine ⟨?_,fun h => (mem_filter.mp (h hb)).2 (.inr (.inl inter_subset_right))⟩
    intro C hc
    obtain ⟨hcL,hn⟩ := mem_filter.mp hc
    exact mem_filter.mpr ⟨hcL,fun h => hn (compatible_uncross hab h (hl _ hbL _ hcL)).1⟩
  · apply card_lt_card
    refine ⟨?_,fun h => (mem_filter.mp (h hb)).2 (.inr (.inr subset_union_right))⟩
    intro C hc
    obtain ⟨hcL,hn⟩ := mem_filter.mp hc
    exact mem_filter.mpr ⟨hcL,fun h => hn (compatible_uncross hab h (hl _ hbL _ hcL)).2⟩

/-- A maximal independent laminar subfamily spans every row compatible
with all its members. -/
private theorem maximal_independent (T : Finset (Finset V)) (row : Finset V → E → ℝ) :
    ∃ L ⊆ T, IsLaminar L ∧ LinearIndepOn ℝ row (↑L : Set (Finset V)) ∧
      ∀ A ∈ T, row A ∉ span ℝ (row '' (↑L : Set (Finset V))) → (crossings L A).Nonempty := by
  classical
  let choices := T.powerset.filter fun L => IsLaminar L ∧ LinearIndepOn ℝ row (↑L : Set (Finset V))
  have hn : choices.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),?_,?_⟩⟩
    · exact fun _ h => (notMem_empty _ h).elim
    · rw [coe_empty]
      exact linearIndepOn_empty ℝ row
  obtain ⟨L,hL,hmax⟩ := exists_max_image choices Finset.card hn
  obtain ⟨hsub,hl,hi⟩ := mem_filter.mp hL
  have ht := mem_powerset.mp hsub
  refine ⟨L,ht,hl,hi,?_⟩
  intro A ha hrow
  by_contra hnone
  have hc : ∀ B ∈ L, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A := by
    intro B hb
    by_contra hn
    exact hnone ⟨B,mem_filter.mpr ⟨hb,hn⟩⟩
  have hnot : A ∉ L := fun h => hrow (subset_span (Set.mem_image_of_mem row h))
  have hmem : insert A L ∈ choices := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset ha ht),hl.insert hc,?_⟩
    rw [coe_insert]
    exact hi.insert hrow
  have hle := hmax _ hmem
  rw [card_insert_of_notMem hnot] at hle
  exact Nat.not_succ_le_self _ hle

/-- The selected subfamily spans every original row, regardless of the
dimension of the original span. -/
theorem exists_spanning
    (huncross : ∀ A ∈ T, ∀ B ∈ T, (A ∩ B).Nonempty → ¬ A ⊆ B → ¬ B ⊆ A →
      A ∩ B ∈ T ∧ A ∪ B ∈ T ∧ row A + row B = row (A ∩ B) + row (A ∪ B)) :
    ∃ L ⊆ T, IsLaminar L ∧ LinearIndependent ℝ (fun i : ↥L => row i.val) ∧
      span ℝ (row '' (↑L : Set (Finset V))) = span ℝ (row '' (↑T : Set (Finset V))) := by
  classical
  obtain ⟨L,ht,hl,hi,hcross⟩ := maximal_independent T row
  refine ⟨L,ht,hl,hi,le_antisymm (span_mono (Set.image_mono ht)) (span_le.mpr ?_)⟩
  let H := span ℝ (row '' (↑L : Set (Finset V)))
  let bad := T.filter fun A => row A ∉ H
  rintro _ ⟨X,hx,rfl⟩
  change row X ∈ H
  by_contra hX
  obtain ⟨A,hA,hmin⟩ := exists_min_image bad (fun A => (crossings L A).card)
    ⟨X,mem_filter.mpr ⟨hx,hX⟩⟩
  obtain ⟨ha,hout⟩ := mem_filter.mp hA
  obtain ⟨B,hB⟩ := hcross A ha hout
  obtain ⟨hb,hab⟩ := mem_filter.mp hB
  obtain ⟨v,hva,hvb⟩ := Finset.not_disjoint_iff.mp (fun h => hab (.inl h))
  obtain ⟨hI,hU,hsum⟩ := huncross A ha B (ht hb) ⟨v,mem_inter.mpr ⟨hva,hvb⟩⟩
    (fun h => hab (.inr (.inl h))) (fun h => hab (.inr (.inr h)))
  have good (Y : Finset V) (hy : Y ∈ T) (h : (crossings L Y).card < (crossings L A).card) :
      row Y ∈ H := by
    by_contra hnot
    exact h.not_ge (hmin Y (mem_filter.mpr ⟨hy,hnot⟩))
  obtain ⟨h1,h2⟩ := fewer_crossings hl hB
  have hs : row A + row B ∈ H := hsum.symm ▸ H.add_mem (good _ hI h1) (good _ hU h2)
  have hrow : row B ∈ H := subset_span (Set.mem_image_of_mem row hb)
  exact hout (by simpa only [add_sub_cancel_right] using H.sub_mem hs hrow)

/-- For a spanning family of rows satisfying the uncrossing identity,
one can choose a laminar basis with one row per column. -/
theorem exists_basis [Fintype E]
    (hspan : span ℝ (row '' (↑T : Set (Finset V))) = ⊤)
    (huncross : ∀ A ∈ T, ∀ B ∈ T, (A ∩ B).Nonempty → ¬ A ⊆ B → ¬ B ⊆ A →
      A ∩ B ∈ T ∧ A ∪ B ∈ T ∧ row A + row B = row (A ∩ B) + row (A ∪ B)) :
    ∃ L ⊆ T, IsLaminar L ∧ LinearIndependent ℝ (fun i : ↥L => row i.val) ∧
      L.card = Fintype.card E := by
  obtain ⟨L,ht,hl,hi,he⟩ := exists_spanning huncross
  refine ⟨L,ht,hl,hi,?_⟩
  have hc := linearIndependent_iff_card_eq_finrank_span.mp hi
  change Fintype.card ↥L =
    Module.finrank ℝ (span ℝ (Set.range fun i : ↥L => row i.val)) at hc
  rw [Set.image_eq_range] at he
  have htop : span ℝ (Set.range fun i : ↥L => row i.val) = ⊤ := he.trans hspan
  rw [Fintype.card_coe,htop,finrank_top,Module.finrank_fintype_fun_eq_card] at hc
  exact hc

end MAP.Laminar
