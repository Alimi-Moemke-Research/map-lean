/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.LowerSufficient
public import MAP.LowerCost
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

/-!
# Replacing a paid triangle by a unit star

A cut in the auxiliary graph is a pair of shores: S on the old vertices
and Z on the star centers. Only the original links retain their costs.
We count the free edges and star spokes with unit capacity.
-/

@[expose] public section
namespace MAP.Lower
open Finset Cslib.Multigraph Cslib.WeightedCut

variable {k : ℕ} {x : Paid k → ℝ} {S : Finset (Vertex k)} {Z : Finset (Triangle k)}

def spokes (S : Finset (Vertex k)) (Z : Finset (Triangle k)) :
    Finset (Triangle k × Fin 3) :=
  univ.filter fun z => ¬ (corner z.1 z.2 ∈ S ↔ z.1 ∈ Z)

@[simp] theorem mem_spokes {T : Triangle k} {c : Fin 3} :
    (T,c) ∈ spokes S Z ↔ ¬ (corner T c ∈ S ↔ T ∈ Z) := by
  simp [spokes]

def oldCut (S : Finset (Vertex k)) : Finset (Paid k) :=
  (edgeCut paid S).filter fun e => e.isLeft

/-- Capacity after the replacement. Z records exactly the centers in the shore. -/
noncomputable def starCapacity (x : Paid k → ℝ) (S : Finset (Vertex k))
    (Z : Finset (Triangle k)) : ℝ :=
  (((edgeCut free S).card + (spokes S Z).card : ℕ) : ℝ) + ∑ e ∈ oldCut S, x e

/-- Put a center in the shore if at least two of its three corners belong to it. -/
noncomputable def majority (S : Finset (Vertex k)) : Finset (Triangle k) :=
  open Classical in univ.filter fun T : Triangle k =>
    (corner T 0 ∈ S ∧ corner T 1 ∈ S) ∨ (corner T 1 ∈ S ∧ corner T 2 ∈ S) ∨
    (corner T 2 ∈ S ∧ corner T 0 ∈ S)

private theorem follows_center {T : Triangle k} {c d : Fin 3}
    (hc : (T,c) ∈ spokes S (majority S)) (hd : d ≠ c) :
    corner T d ∈ S ↔ T ∈ majority S := by
  have two (i j : Fin 3) (hne : i ≠ j) :
      (corner T i ∈ S → corner T j ∈ S → T ∈ majority S) ∧
      (corner T i ∉ S → corner T j ∉ S → T ∉ majority S) := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;>
      simp [majority] at hne ⊢ <;> tauto
  have := two d c hd
  rw [mem_spokes] at hc
  tauto

private theorem same_spoke {T : Triangle k} {c d : Fin 3}
    (hc : (T,c) ∈ spokes S (majority S)) (hd : (T,d) ∈ spokes S (majority S)) :
    c = d := by
  by_contra hn
  exact (mem_spokes.mp hc) (follows_center hd hn)

private def side (a : Fin 3) (z : Triangle k × Fin 3) : Paid k :=
  tri z.1 (z.2+a)

private theorem side_inj (a : Fin 3) : Function.Injective (side (k := k) a) := by
  rintro ⟨T,c⟩ ⟨U,d⟩ he
  obtain ⟨rfl,h⟩ := Prod.mk.inj (Sum.inr.inj he)
  exact congrArg (Prod.mk T) (add_right_cancel h)

private theorem sides_cross (z : Triangle k × Fin 3) (h : z ∈ spokes S (majority S)) :
    side 1 z ∈ edgeCut paid S ∧ side 2 z ∈ edgeCut paid S := by
  rcases z with ⟨T,c⟩
  have ne : ∀ i : Fin 3, i+1 ≠ i ∧ i+2 ≠ i := by decide
  exact triangle_crossings S T c
    (fun e => mem_spokes.mp h (e.trans (follows_center h (ne c).1)))
    (fun e => mem_spokes.mp h (e.trans (follows_center h (ne c).2)))

/-- Each crossing spoke is paid for by the two edges incident to its
minority corner. No two spokes charge the same label. -/
theorem majority_capacity (hx : ∀ e, 0 ≤ x e)
    (ht : ∀ T c, 1 ≤ x (tri T (c+1)) + x (tri T (c+2))) (S : Finset (Vertex k)) :
    starCapacity x S (majority S) ≤
      ((edgeCut free S).card : ℝ) + ∑ e ∈ edgeCut paid S, x e := by
  let A := spokes S (majority S)
  let D := A.image (side 1) ∪ A.image (side 2)
  have hd : Disjoint (A.image (side 1)) (A.image (side 2)) := by
    apply disjoint_left.mpr
    intro e he hf
    obtain ⟨⟨T,c⟩,hc,rfl⟩ := mem_image.mp he
    obtain ⟨⟨U,d⟩,hd,h⟩ := mem_image.mp hf
    obtain ⟨rfl,_⟩ := Prod.mk.inj (Sum.inr.inj h)
    have := same_spoke hc hd
    subst d
    exact tri_ne U c h.symm
  have hs : D ⊆ edgeCut paid S := by
    apply union_subset
    · exact image_subset_iff.mpr fun z hz => (sides_cross z hz).1
    · exact image_subset_iff.mpr fun z hz => (sides_cross z hz).2
  have hdis : Disjoint D (oldCut S) := by
    apply disjoint_left.mpr
    intro e he ho
    rcases mem_union.mp he with h|h <;>
      obtain ⟨z,_,rfl⟩ := mem_image.mp h <;> simp [oldCut,side,tri] at ho
  have hcost : (A.card : ℝ) ≤ ∑ e ∈ D, x e := by
    rw [show D = _ ∪ _ from rfl, sum_union hd,
      sum_image (side_inj 1).injOn, sum_image (side_inj 2).injOn, ← sum_add_distrib]
    simpa only [sum_const,nsmul_eq_mul,mul_one] using
      (sum_le_sum (s := A) (f := fun _ => (1:ℝ))
        (g := fun z => x (side 1 z) + x (side 2 z)) fun z _ => ht z.1 z.2)
  have hsub := sum_le_sum_of_subset_of_nonneg
    (union_subset hs (show oldCut S ⊆ edgeCut paid S from filter_subset _ _))
    (fun e _ _ => hx e)
  rw [sum_union hdis] at hsub
  rw [starCapacity,Nat.cast_add,add_assoc]
  exact add_le_add le_rfl ((add_le_add hcost le_rfl).trans hsub)

/-- With just one crossing unit edge, contracting all noncrossing spokes
gives a shore of the original tree cutting a single free edge. A crossing
spoke subdivides that same edge. -/
theorem one_unit_reduction (hS : IsNonTrivialCut S)
    (hu : (edgeCut free S).card + (spokes S Z).card < 2) :
    (edgeCut free S).card + (spokes S Z).card = 1 ∧
    ∃ R : Finset (Vertex k), Unsplit R ∧ (edgeCut free R).card = 1 ∧
      edgeCut paid R ⊆ edgeCut paid S := by
  by_cases hs : (spokes S Z).card = 0
  · have allCorners (T : Triangle k) (c : Fin 3) : corner T c ∈ S ↔ T ∈ Z := by
      by_contra h
      have hh := mem_spokes.mpr h
      rw [card_eq_zero.mp hs] at hh
      exact notMem_empty _ hh
    have h : Unsplit S := fun T c => (allCorners T c).trans (allCorners T 0).symm
    have hn : (edgeCut free S).card ≠ 0 := by
      intro he
      rcases h.empty_or_univ (card_eq_zero.mp he) with e | e
      · exact hS.1.ne_empty e
      · exact hS.2 e
    exact ⟨by omega,S,h,by omega,Subset.rfl⟩
  have hf := card_eq_zero.mp (show (edgeCut free S).card = 0 by omega)
  obtain ⟨⟨T,c⟩,he⟩ := card_eq_one.mp (show (spokes S Z).card = 1 by omega)
  have hc : ¬ (corner T c ∈ S ↔ T ∈ Z) := mem_spokes.mp (by rw [he]; simp)
  have follow (U : Triangle k) (d : Fin 3) (hd : (U,d) ≠ (T,c)) :
      corner U d ∈ S ↔ U ∈ Z := by
    by_contra hn
    have := mem_spokes.mpr hn
    rw [he,mem_singleton] at this
    exact hd this
  have hr : Unsplit (symmDiff S {corner T c}) := by
    apply toggle_unsplit
    · exact fun U d e hd he' => (follow U d hd).trans (follow U e he').symm
    · have ne : ∀ i : Fin 3, i+1 ≠ i := by decide
      exact fun h => hc (h.trans (follow T (c+1) (by simp [ne c])))
  exact ⟨by omega,_,hr,by rw [toggle_free S hf,card_singleton],toggle_paid_subset S hf T c hr⟩

/-- All choices of center sides satisfy the cut inequality in the star
graph, provided the old vertices meet both sides. -/
theorem star_capacity_lower (hx : ∀ e, 0 ≤ x e)
    (hr : CaterpillarRows k (xF x) (xG x)) (hS : IsNonTrivialCut S)
    (Z : Finset (Triangle k)) : 2 ≤ starCapacity x S Z := by
  unfold starCapacity
  by_cases hu : (edgeCut free S).card + (spokes S Z).card < 2
  · obtain ⟨he,R,hR,hf,hsub⟩ := one_unit_reduction hS hu
    have hs : edgeCut paid R ⊆ oldCut S := by
      intro e ho
      refine mem_filter.mpr ⟨hsub ho,?_⟩
      rcases e with i | ⟨T,c⟩
      · rfl
      · exact False.elim ((tri_cut_iff R T c).mp ho ((hR T _).trans (hR T _).symm))
    have hb := (hR.paid_one hf hx hr).trans
      (sum_le_sum_of_subset_of_nonneg hs (fun e _ _ => hx e))
    rw [he,Nat.cast_one]
    linarith only [hb]
  have h : (2 : ℝ) ≤ (((edgeCut free S).card + (spokes S Z).card : ℕ) : ℝ) := by
    exact_mod_cast not_lt.mp hu
  exact h.trans (le_add_of_nonneg_right (sum_nonneg fun e _ => hx e))

theorem star_sufficient (hx : ∀ e, 0 ≤ x e)
    (hr : CaterpillarRows k (xF x) (xG x))
    (ht : ∀ T c, 1 ≤ x (tri T (c+1)) + x (tri T (c+2))) :
    (network k).CutBounds x := by
  intro S hS
  exact (star_capacity_lower hx hr hS (majority S)).trans (majority_capacity hx ht S)

/-- The cut inequalities separate exactly into the two caterpillar rows
and the three corner inequalities of every triangle. -/
theorem lp_iff_rows (x : Paid k → ℝ) :
    (network k).LPFeasible x ↔ (∀ e, 0 ≤ x e ∧ x e ≤ 1) ∧
      CaterpillarRows k (xF x) (xG x) ∧
      ∀ T c, 1 ≤ x (tri T (c+1)) + x (tri T (c+2)) := by
  constructor
  · intro hx
    exact ⟨hx.1,original_rows hx.2,triangle_rows hx.2⟩
  · rintro ⟨hb,hr,ht⟩
    exact ⟨hb,star_sufficient (fun e => (hb e).1) hr ht⟩

theorem feasible_iff_rows (P : Finset (Paid k)) :
    (network k).Feasible P ↔ CaterpillarRows k (xF (indicator P)) (xG (indicator P)) ∧
      ∀ T c, 1 ≤ indicator P (tri T (c+1)) + indicator P (tri T (c+2)) := by
  have hb (e) : 0 ≤ indicator P e ∧ indicator P e ≤ 1 := by
    rcases indicator_binary P e with h|h <;> simp [h]
  rw [← indicator_feasible,lp_iff_rows,and_iff_right hb]

end MAP.Lower
