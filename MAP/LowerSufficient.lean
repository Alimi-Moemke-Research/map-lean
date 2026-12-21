/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.LowerToggle
public import MAP.LowerTriangles
public import MAP.Caterpillar
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Sufficiency of the rows in Section 7

We charge one unit to each split triangle. If there are no split
triangles, a single free crossing determines the cut up to complement.
If just one triangle splits and the cut has no free edge, moving its
minority corner gives an unsplit cut with one free crossing. Its paid
links and the two charged triangle edges are disjoint.
-/

@[expose] public section
namespace MAP.Lower

open Finset Cslib.Multigraph Cslib.WeightedCut

variable {k : ℕ} {x : Paid k → ℝ} {S R : Finset (Vertex k)}

private theorem Unsplit.paid_eq (hs : Unsplit S) (hr : Unsplit R)
    (he : edgeCut free S = edgeCut free R) : edgeCut paid S = edgeCut paid R := by
  rcases hs.eq_or_compl hr he with rfl | rfl
  · rfl
  · exact edgeCut_compl _ _

theorem Unsplit.paid_one (hs : Unsplit S) (h1 : (edgeCut free S).card = 1)
    (hx : ∀ e, 0 ≤ x e) (hrows : CaterpillarRows k (xF x) (xG x)) :
    1 ≤ ∑ e ∈ edgeCut paid S, x e := by
  obtain ⟨hp,hl⟩ := (caterpillar_rows_iff x).mp hrows.2
  obtain ⟨a,ha⟩ := card_eq_one.mp h1
  rcases a with i | i | j | ⟨j,b⟩
  · have hu : Unsplit (pathShore i) := by
      intro T c
      simp only [mem_pathShore,level_corner]
    rw [hs.paid_eq hu (ha.trans (path_free i).symm)]
    exact hp i
  · have hu : Unsplit ({leaf i.castSucc.succ} : Finset (Vertex k)) := by
      intro T c
      simp [corner,leaf]
    rw [hs.paid_eq hu (ha.trans (leaf_free i).symm)]
    exact hl i
  · rw [hs.paid_eq (arm_unsplit j) (ha.trans (arm_free j).symm)]
    let i : Fin k := ⟨j.val+1,by omega⟩
    exact (hl i).trans (sum_le_sum_of_subset_of_nonneg (leaf_paid_subset_arm j)
      (fun e _ _ => hx e))
  · exact False.elim (hs.ne_bridge j b ha)

private def twoEdges (T : Triangle k) (c : Fin 3) : Finset (Paid k) :=
  {tri T (c+1),tri T (c+2)}

private theorem two_cross {T : Triangle k} {c : Fin 3}
    (h1 : ¬ (corner T c ∈ S ↔ corner T (c+1) ∈ S))
    (h2 : ¬ (corner T c ∈ S ↔ corner T (c+2) ∈ S)) :
    twoEdges T c ⊆ edgeCut paid S := by
  obtain ⟨h,h'⟩ := triangle_crossings S T c h1 h2
  exact insert_subset h (singleton_subset_iff.mpr h')

private theorem two_pay (ht : ∀ T c, 1 ≤ x (tri T (c+1)) + x (tri T (c+2)))
    (T : Triangle k) (c : Fin 3) : 1 ≤ ∑ e ∈ twoEdges T c, x e := by
  rw [twoEdges,sum_insert (by simpa only [mem_singleton] using tri_ne T c),sum_singleton]
  exact ht T c

private theorem two_units (hx : ∀ e, 0 ≤ x e)
    {A B : Finset (Paid k)} (hd : Disjoint A B)
    (ha : A ⊆ edgeCut paid S) (hb : B ⊆ edgeCut paid S)
    (ha' : 1 ≤ ∑ e ∈ A, x e) (hb' : 1 ≤ ∑ e ∈ B, x e) :
    2 ≤ ∑ e ∈ edgeCut paid S, x e := by
  have hc := sum_le_sum_of_subset_of_nonneg (union_subset ha hb) (fun e _ _ => hx e)
  rw [sum_union hd] at hc
  linarith

theorem sufficient (hx : ∀ e, 0 ≤ x e)
    (hrows : CaterpillarRows k (xF x) (xG x))
    (ht : ∀ T c, 1 ≤ x (tri T (c+1)) + x (tri T (c+2))) :
    (network k).CutBounds x := by
  intro S hS
  rw [network_free, network_paid]
  by_cases hu : Unsplit S
  · have hn : (edgeCut free S).card ≠ 0 := by
      intro he
      rcases hu.empty_or_univ (card_eq_zero.mp he) with h | h
      · exact hS.1.ne_empty h
      · exact hS.2 h
    by_cases h1 : (edgeCut free S).card = 1
    · have h := hu.paid_one h1 hx hrows
      rw [h1,Nat.cast_one]
      linarith
    have hc : (2 : ℝ) ≤ (edgeCut free S).card := by exact_mod_cast (show 2 ≤ (edgeCut free S).card by omega)
    exact hc.trans (le_add_of_nonneg_right (sum_nonneg fun e _ => hx e))
  obtain ⟨T,hT⟩ := not_forall.mp hu
  obtain ⟨c,h1,h2⟩ := minority_corner S T hT
  have ha := two_cross h1 h2
  have hp := two_pay ht T c
  by_cases hf : edgeCut free S = ∅
  · rw [hf,card_empty,Nat.cast_zero,zero_add]
    by_cases hrest : ∀ U, U ≠ T → ∀ d, corner U d ∈ S ↔ corner U 0 ∈ S
    · obtain ⟨R,hr,hc,hs⟩ := toggle_split S hf T c h1 h2 hrest
      refine two_units hx ?_ ha hs hp (hr.paid_one hc hx hrows)
      have hn (i : Fin 3) : tri T i ∉ edgeCut paid R := fun he =>
        (tri_cut_iff R T i).mp he ((hr T _).trans (hr T _).symm)
      simp [twoEdges,hn]
    obtain ⟨U,hu⟩ := not_forall.mp hrest
    obtain ⟨hne,hU⟩ := not_imp.mp hu
    obtain ⟨d,h3,h4⟩ := minority_corner S U hU
    refine two_units hx ?_ ha (two_cross h3 h4) hp (two_pay ht U d)
    simp [twoEdges,tri,hne]
  have hc : (1 : ℝ) ≤ (edgeCut free S).card := by
    exact_mod_cast (card_pos.mpr (ne_empty_iff_nonempty.mp hf))
  have hb := hp.trans (sum_le_sum_of_subset_of_nonneg ha (fun e _ _ => hx e))
  linarith

end MAP.Lower
