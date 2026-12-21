/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Spec
import MAP.EvenCuts
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Restoring the upper bounds of the two-edge cut relaxation

Reduce one coordinate above one to one. Any cut that becomes deficient
contains this label and has total remaining mass below one. Two different
such boundaries would give an original cut of mass below two by taking
the symmetric difference. A single additional label therefore suffices
to restore all deficient cuts, using at most the released mass.
-/

@[expose] public section
namespace MAP.Network

open Finset Cslib.Multigraph Cslib.WeightedCut

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : Network V F E)

private theorem symm_cut {I : Type} [Fintype I] (ends : I → Sym2 V) (S T : Finset V)
    (i : I) : i ∈ edgeCut ends ((S \ T) ∪ (T \ S)) ↔
      (i ∈ edgeCut ends S ∧ i ∉ edgeCut ends T) ∨ (i ∈ edgeCut ends T ∧ i ∉ edgeCut ends S) := by
  obtain ⟨a,b,he⟩ : ∃ a b, ends i = s(a,b) := by
    obtain ⟨a,b⟩ := ends i
    exact ⟨a,b,rfl⟩
  simp only [EvenCuts.mem_cut_of_eq he,mem_union,mem_sdiff]
  grind

private def deficient (x : E → ℝ) (e : E) (S : Finset V) : Prop :=
  e ∈ edgeCut G.paid S ∧ edgeCut G.free S = ∅ ∧
  (∑ i ∈ (edgeCut G.paid S).erase e, x i) < 1

private theorem deficient_of_clip {x : E → ℝ} (hn : ∀ i, 0 ≤ x i) (hx : G.CutBounds x)
    (e : E) (S : Finset V) (hS : IsNonTrivialCut S)
    (hl : (edgeCut G.free S).card + (∑ i ∈ edgeCut G.paid S, Function.update x e 1 i) < (2 : ℝ)) :
    G.deficient x e S := by
  have he : e ∈ edgeCut G.paid S := by
    by_contra he
    rw [sum_update_of_notMem he] at hl
    exact hl.not_ge (hx S hS)
  rw [sum_update_of_mem he,sdiff_singleton_eq_erase] at hl
  have hp : (0 : ℝ) ≤ ∑ i ∈ (edgeCut G.paid S).erase e, x i := sum_nonneg fun i _ => hn i
  have hfree : ((edgeCut G.free S).card : ℝ) < 1 := by linarith only [hl,hp]
  refine ⟨he,card_eq_zero.mp (Nat.cast_lt_one.mp hfree),?_⟩
  linarith only [hl,Nat.cast_nonneg (α := ℝ) (edgeCut G.free S).card]

private theorem deficient_subset {x : E → ℝ} (hn : ∀ i, 0 ≤ x i) (hx : G.CutBounds x)
    {e : E} {S T : Finset V} (hS : G.deficient x e S) (hT : G.deficient x e T) :
    edgeCut G.paid S ⊆ edgeCut G.paid T := by
  intro i hi
  by_contra hit
  let U := (S \ T) ∪ (T \ S)
  have hc : i ∈ edgeCut G.paid U := (symm_cut G.paid S T i).mpr (.inl ⟨hi,hit⟩)
  obtain ⟨a,ha,b,hb,_⟩ := mem_edgeCut.mp hc
  have hu : IsNonTrivialCut U := ⟨⟨a,ha⟩,fun h => mem_compl.mp hb (h.symm ▸ mem_univ b)⟩
  have hf : edgeCut G.free U = ∅ := by
    refine eq_empty_of_forall_notMem fun f h => ?_
    have he := (symm_cut G.free S T f).mp h
    simp [hS.2.1,hT.2.1] at he
  let A := (edgeCut G.paid S).erase e
  let B := (edgeCut G.paid T).erase e
  have hsub : edgeCut G.paid U ⊆ A ∪ B := by
    intro j hj
    rcases (symm_cut G.paid S T j).mp hj with ⟨h,h'⟩ | ⟨h,h'⟩
    · exact mem_union_left _ (mem_erase.mpr ⟨fun he => h' (he.symm ▸ hT.1),h⟩)
    · exact mem_union_right _ (mem_erase.mpr ⟨fun he => h' (he.symm ▸ hS.1),h⟩)
  have hle : (∑ i ∈ edgeCut G.paid U, x i) ≤ ∑ i ∈ A ∪ B, x i :=
    sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hn j)
  have hgt := hx U hu
  rw [hf, card_empty, Nat.cast_zero, zero_add] at hgt
  have he : (∑ i ∈ A ∪ B, x i) + (∑ i ∈ A ∩ B, x i) = (∑ i ∈ A, x i) + ∑ i ∈ B, x i :=
    sum_union_inter
  have hi' : (0 : ℝ) ≤ ∑ i ∈ A ∩ B, x i := sum_nonneg fun j _ => hn j
  have ha' : (∑ i ∈ A, x i) < 1 := hS.2.2
  have hb' : (∑ i ∈ B, x i) < 1 := hT.2.2
  linarith only [hle,hgt,he,hi',ha',hb']

private noncomputable def heavy (x : E → ℝ) : Finset E := univ.filter (fun i => 1 < x i)

private theorem clip_repair (hall : G.Feasible univ) {x : E → ℝ}
    (hn : ∀ i, 0 ≤ x i) (hx : G.CutBounds x) (e : E) (he : 1 < x e) :
    ∃ z : E → ℝ, (∀ i, 0 ≤ z i) ∧ G.CutBounds z ∧
      (∑ i, z i) ≤ (∑ i, x i) ∧ heavy z ⊂ heavy x := by
  let y := Function.update x e 1
  have hyn (i : E) : 0 ≤ y i := by
    by_cases h : i = e
    · simp [y,h]
    · simpa only [y,Function.update_of_ne h] using hn i
  have hycost : (∑ i, y i) + (x e - 1) = ∑ i, x i := by
    rw [show y = Function.update x e 1 from rfl,sum_update_of_mem (mem_univ e),
      sdiff_singleton_eq_erase,← add_sum_erase univ x (mem_univ e)]
    linarith only
  have hsub : heavy y ⊆ heavy x := by
    intro i hi
    by_cases h : i = e
    · exact mem_filter.mpr ⟨mem_univ _,h.symm ▸ he⟩
    · simpa only [heavy,mem_filter,y,Function.update_of_ne h] using hi
  have hys : heavy y ⊂ heavy x := by
    apply (ssubset_iff_of_subset hsub).mpr
    exact ⟨e,mem_filter.mpr ⟨mem_univ _,he⟩,by simp [heavy,y]⟩
  by_cases hy : G.CutBounds y
  · exact ⟨y,hyn,hy,by linarith only [hycost,he],hys⟩
  unfold CutBounds at hy
  obtain ⟨S,hS⟩ := not_forall.mp hy
  obtain ⟨hs,hlt⟩ := not_imp.mp hS
  have hc := G.deficient_of_clip hn hx e S hs (lt_of_not_ge hlt)
  have hc2 : 1 < (edgeCut G.paid S).card := by
    have := hall S hs
    rw [hc.2.1,card_empty,zero_add,inter_univ] at this
    exact this
  obtain ⟨f,hf,hfe⟩ := exists_mem_ne hc2 e
  let d := 1 - ∑ i ∈ (edgeCut G.paid S).erase e, x i
  have hd : 0 ≤ d := sub_nonneg.mpr hc.2.2.le
  have hcost : d ≤ x e - 1 := by
    have hc' := hx S hs
    rw [hc.2.1,card_empty,Nat.cast_zero,zero_add,← add_sum_erase _ x hc.1] at hc'
    unfold d
    linarith only [hc']
  have hbox : y f + d ≤ 1 := by
    have hle : x f ≤ ∑ i ∈ (edgeCut G.paid S).erase e, x i :=
      single_le_sum (fun i _ => hn i) (mem_erase.mpr ⟨hfe,hf⟩)
    rw [show y f = x f from Function.update_of_ne hfe 1 x]
    unfold d
    linarith only [hle]
  let z := fun i => y i + if i = f then d else 0
  have hzsum (A : Finset E) : (∑ i ∈ A, z i) = (∑ i ∈ A, y i) + if f ∈ A then d else 0 := by
    unfold z
    rw [sum_add_distrib,sum_ite_eq']
  refine ⟨z,?_,?_,?_,?_⟩
  · intro i
    exact add_nonneg (hyn i) (by split <;> first | assumption | exact le_rfl)
  · intro T ht
    rw [hzsum]
    by_cases h : (2 : ℝ) ≤ (edgeCut G.free T).card + ∑ i ∈ edgeCut G.paid T, y i
    · rw [← add_assoc]
      exact h.trans (le_add_of_nonneg_right (by split <;> first | assumption | exact le_rfl))
    have hc' := G.deficient_of_clip hn hx e T ht (lt_of_not_ge h)
    have heq := Subset.antisymm (G.deficient_subset hn hx hc' hc) (G.deficient_subset hn hx hc hc')
    rw [hc'.2.1,card_empty,Nat.cast_zero,zero_add,heq,ite_eq_left hf]
    unfold y d
    rw [sum_update_of_mem hc.1,sdiff_singleton_eq_erase]
    linarith
  · rw [hzsum,ite_eq_left (mem_univ f)]
    linarith only [hycost,hcost]
  · have hzy : heavy z ⊆ heavy y := by
      intro i hi
      by_cases h : i = f
      · subst i
        have hg := (mem_filter.mp hi).2
        simp only [z,ite_true] at hg
        exact (hg.not_ge hbox).elim
      · simpa only [heavy,mem_filter,z,ite_eq_right h,add_zero] using hi
    exact hzy.trans_ssubset hys

/-- On a feasible full graph, the unboxed relaxation has no cost advantage.
The free labels are arbitrary and each paid label has unit cost. -/
theorem box_repair (hall : G.Feasible univ) (x : E → ℝ)
    (hn : ∀ i, 0 ≤ x i) (hx : G.CutBounds x) :
    ∃ z : E → ℝ, G.LPFeasible z ∧ (∑ i, z i) ≤ ∑ i, x i := by
  by_cases h : (heavy x).Nonempty
  · obtain ⟨e,he⟩ := h
    obtain ⟨y,hyn,hy,hle,hs⟩ := G.clip_repair hall hn hx e (mem_filter.mp he).2
    obtain ⟨z,hz,hzy⟩ := box_repair hall y hyn hy
    exact ⟨z,hz,hzy.trans hle⟩
  · refine ⟨x,⟨fun i => ⟨hn i,le_of_not_gt fun hi => ?_⟩,hx⟩,le_rfl⟩
    exact h ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
termination_by (heavy x).card
decreasing_by exact card_lt_card hs

/-- For every budget the boxed and unboxed cut relaxations agree on feasibility. -/
theorem boxed_budget_iff (hall : G.Feasible univ) (B : ℝ) :
    (∃ x : E → ℝ, G.LPFeasible x ∧ (∑ i, x i) ≤ B) ↔
    (∃ x : E → ℝ, (∀ i, 0 ≤ x i) ∧ G.CutBounds x ∧ (∑ i, x i) ≤ B) := by
  constructor
  · rintro ⟨x,hx,hb⟩
    exact ⟨x,fun i => (hx.1 i).1,hx.2,hb⟩
  · rintro ⟨x,hn,hx,hb⟩
    obtain ⟨z,hz,hzx⟩ := G.box_repair hall x hn hx
    exact ⟨z,hz,hzx.trans hb⟩

end MAP.Network
