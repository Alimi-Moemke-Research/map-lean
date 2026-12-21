/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.PerfectSplit
import all MAP.BoxRepair
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Appendix F: one clipping argument for both projections

We reuse the deficient-cut lemmas from BoxRepair. For the integral case
the invariant we need is just that every positive entry is at least one.
On a deficient cut all other entries then vanish, so the repair adds one
to a zero entry. The final box constraints force a zero-one solution.
-/

@[expose] public section
namespace MAP.Network

open Finset Cslib.Multigraph Cslib.WeightedCut

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : Network V F E)

private theorem repair_step (hall : G.Feasible univ) {x : E → ℝ}
    (hn : ∀ i, 0 ≤ x i) (hx : G.CutBounds x) (e : E) (he : 1 < x e) :
    ∃ z : E → ℝ, (∀ i, 0 ≤ z i) ∧ G.CutBounds z ∧
      (∑ i, z i) ≤ (∑ i, x i) ∧ heavy z ⊂ heavy x ∧
      ((∀ i, x i = 0 ∨ 1 ≤ x i) → ∀ i, z i = 0 ∨ 1 ≤ z i) := by
  let y := Function.update x e 1
  have hyn (i : E) : 0 ≤ y i := by
    by_cases h : i = e
    · simp [y,h]
    · simpa only [y,Function.update_of_ne h] using hn i
  have hycost : (∑ i, y i) + (x e - 1) = ∑ i, x i := by
    unfold y
    rw [sum_update_of_mem (mem_univ e),sdiff_singleton_eq_erase,
      ← add_sum_erase univ x (mem_univ e)]
    linarith only
  have hys : heavy y ⊂ heavy x := by
    have hsub : heavy y ⊆ heavy x := by
      intro i hi
      by_cases h : i = e
      · exact mem_filter.mpr ⟨mem_univ _,h.symm ▸ he⟩
      · simpa only [heavy,mem_filter,y,Function.update_of_ne h] using hi
    exact (ssubset_iff_of_subset hsub).mpr
      ⟨e,mem_filter.mpr ⟨mem_univ _,he⟩,by simp [heavy,y]⟩
  have hyint (hi : ∀ i, x i = 0 ∨ 1 ≤ x i) (i : E) : y i = 0 ∨ 1 ≤ y i := by
    by_cases h : i = e
    · simp [y,h]
    · simpa only [y,Function.update_of_ne h] using hi i
  by_cases hy : G.CutBounds y
  · exact ⟨y,hyn,hy,by linarith only [hycost,he],hys,hyint⟩
  unfold CutBounds at hy
  obtain ⟨S,hS⟩ := not_forall.mp hy
  obtain ⟨hs,hlt⟩ := not_imp.mp hS
  have hc := G.deficient_of_clip hn hx e S hs (lt_of_not_ge hlt)
  have hc2 := hall S hs
  rw [hc.2.1,card_empty,zero_add,inter_univ] at hc2
  obtain ⟨f,hf,hfe⟩ := exists_mem_ne hc2 e
  let B := (edgeCut G.paid S).erase e
  let d := 1 - ∑ i ∈ B, x i
  have hd : 0 ≤ d := sub_nonneg.mpr hc.2.2.le
  have hcost : d ≤ x e - 1 := by
    have hc' := hx S hs
    rw [hc.2.1,card_empty,Nat.cast_zero,zero_add,← add_sum_erase _ x hc.1] at hc'
    unfold d B
    linarith only [hc']
  have hbound (i : E) (hi : i ∈ B) : x i ≤ ∑ j ∈ B, x j :=
    single_le_sum (fun j _ => hn j) hi
  have hbox : y f + d ≤ 1 := by
    rw [show y f = x f from Function.update_of_ne hfe 1 x]
    unfold d
    linarith only [hbound f (mem_erase.mpr ⟨hfe,hf⟩)]
  let z := fun i => y i + if i = f then d else 0
  have hzsum (A : Finset E) : (∑ i ∈ A, z i) = (∑ i ∈ A, y i) + if f ∈ A then d else 0 := by
    unfold z
    rw [sum_add_distrib,sum_ite_eq']
  refine ⟨z,fun i => add_nonneg (hyn i) (by split <;> first | assumption | exact le_rfl),
    ?_,?_,?_,?_⟩
  · intro T ht
    rw [hzsum]
    by_cases h : (2 : ℝ) ≤ (edgeCut G.free T).card + ∑ i ∈ edgeCut G.paid T, y i
    · rw [← add_assoc]
      exact h.trans (le_add_of_nonneg_right (by split <;> first | assumption | exact le_rfl))
    have hc' := G.deficient_of_clip hn hx e T ht (lt_of_not_ge h)
    have heq := Subset.antisymm (G.deficient_subset hn hx hc' hc) (G.deficient_subset hn hx hc hc')
    rw [hc'.2.1,card_empty,Nat.cast_zero,zero_add,heq,ite_eq_left hf]
    unfold y d B
    rw [sum_update_of_mem hc.1,sdiff_singleton_eq_erase]
    linarith only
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
  · intro hi i
    by_cases h : i = f
    · have hzero : (∑ j ∈ B, x j) = 0 := by
        apply sum_eq_zero
        intro j hj
        exact (hi j).resolve_right (not_le.mpr ((hbound j hj).trans_lt hc.2.2))
      right
      simp [z,h,d,hzero,hyn]
    · simpa only [z,ite_eq_right h,add_zero] using hyint hi i

/-- Clipping preserves the unit-cost budget and gives an integral vector
whenever the input is integral, including multiplicities greater than one. -/
theorem box_repair_preserving (hall : G.Feasible univ) (x : E → ℝ)
    (hn : ∀ i, 0 ≤ x i) (hx : G.CutBounds x) :
    ∃ z : E → ℝ, G.LPFeasible z ∧ (∑ i, z i) ≤ (∑ i, x i) ∧
      ((∀ i, x i = 0 ∨ 1 ≤ x i) → ∀ i, z i = 0 ∨ z i = 1) := by
  by_cases h : (heavy x).Nonempty
  · obtain ⟨e,he⟩ := h
    obtain ⟨y,hyn,hy,hle,hs,hint⟩ := G.repair_step hall hn hx e (mem_filter.mp he).2
    obtain ⟨z,hz,hzy,hzi⟩ := box_repair_preserving hall y hyn hy
    exact ⟨z,hz,hzy.trans hle,fun h => hzi (hint h)⟩
  · have h1 (i) : x i ≤ 1 := le_of_not_gt fun hi =>
      h ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    exact ⟨x,⟨fun i => ⟨hn i,h1 i⟩,hx⟩,le_rfl,
      fun hi i => (hi i).imp_right (fun h => le_antisymm (h1 i) h)⟩
termination_by (heavy x).card
decreasing_by exact card_lt_card hs

/-- In particular, projected multiplicities give a set of original labels. -/
theorem subset_of_multiplicities (hall : G.Feasible univ) (x : E → ℕ)
    (hx : ∀ S : Finset V, IsNonTrivialCut S →
      2 ≤ (edgeCut G.free S).card + ∑ e ∈ edgeCut G.paid S, x e) :
    ∃ P : Finset E, G.Feasible P ∧ P.card ≤ ∑ e, x e := by
  have hc : G.CutBounds (fun i => (x i : ℝ)) := by
    intro S hS
    simpa only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_sum] using
      (Nat.cast_le (α := ℝ)).mpr (hx S hS)
  obtain ⟨z,hz,hcost,hint⟩ :=
    G.box_repair_preserving hall _ (fun i => Nat.cast_nonneg _) hc
  have hi := hint (fun i => by
    rcases Nat.eq_zero_or_pos (x i) with h | h
    · left; simp [h]
    · right; exact_mod_cast h)
  let P := univ.filter (fun i => z i = 1)
  have he (A : Finset E) : (∑ i ∈ A, z i) = ((A ∩ P).card : ℝ) := by
    have hA : A ∩ P = A.filter (fun i => z i = 1) := by ext; simp [P]
    rw [hA,card_filter,Nat.cast_sum]
    apply sum_congr rfl
    intro i _
    rcases hi i with h | h <;> simp [h]
  refine ⟨P,?_,?_⟩
  · intro S hS
    have hh := hz.2 S hS
    rw [he] at hh
    exact_mod_cast hh
  · rw [he,univ_inter] at hcost
    exact_mod_cast hcost

end MAP.Network

namespace MAP.PerfectSplit

open Finset Cslib.Multigraph Cslib.WeightedCut

variable {V F E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype F] (G : Network V F E) (v : V)

/-- Both projections use the same sum over realizations followed by clipping.
In the integral case each nonzero sum contains a unit contribution. -/
theorem project_preserving (hall : G.Feasible univ) (y : Paid G v → ℝ)
    (hy : (split G v).LPFeasible y) :
    ∃ x : E → ℝ, G.LPFeasible x ∧ (∑ e, x e) ≤ (∑ d, y d) ∧
      ((∀ d, y d = 0 ∨ y d = 1) → ∀ e, x e = 0 ∨ x e = 1) := by
  have hn : ∀ e, 0 ≤ merge G v y e := fun _ => sum_nonneg fun d _ => (hy.1 d).1
  have hc : G.CutBounds (merge G v y) := by
    intro T ht
    have hh := hy.2 _ (expand_nontrivial v ht)
    rw [free_expand] at hh
    rw [merge_cut]
    exact hh
  obtain ⟨x,hx,hb,hi⟩ := G.box_repair_preserving hall _ hn hc
  rw [merge_sum] at hb
  refine ⟨x,hx,hb,fun hy' => hi (fun e => ?_)⟩
  let A := univ.filter (fun d => original G v d = e)
  by_cases h : ∃ d ∈ A, y d = 1
  · obtain ⟨d,hd,he⟩ := h
    exact Or.inr (he.symm.trans_le (single_le_sum (fun j _ => (hy.1 j).1) hd))
  · exact Or.inl (sum_eq_zero (fun d hd => (hy' d).resolve_right (fun he => h ⟨d,hd,he⟩)))

end MAP.PerfectSplit
