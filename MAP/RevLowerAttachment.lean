/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.RevLowerWeights
public import MAP.AttachmentGraphOptima
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Appendix G by weighted caterpillar optimality

In the indexed network, a site j denotes the incoming link at v_{j+1}.
Thus the charge for a left attachment discounts the original mass at j.
The integral construction uses the existing topological prefix proof
in MAP.Attachment.Reduced.threshold and two_crossings.
-/

@[expose] public section
namespace MAP.Attachment
open Finset MAP.Lower

variable {k : ℕ} {f g : ℕ → ℝ} {s : ℕ → Choice}

/-- A half discount on any subset of the original masses, including the
constant term in each left-corner inequality. -/
theorem discounted_charge (hr : CaterpillarRows k f g)
    {A : Finset ℕ} (ha : A ⊆ range (k+1)) :
    (∑ i ∈ range (k+1), p i) + (∑ j ∈ A, (1 - p j) / 2) ≤
      caterpillarCost k f g + ∑ j ∈ A, (1 - (f j + g j)) / 2 := by
  let w (j : ℕ) : ℝ := if j ∈ A then 1/2 else 1
  have hw (j : ℕ) (_ : j ≤ k) : 1/2 ≤ w j ∧ w j ≤ 1 := by
    unfold w
    split <;> norm_num
  have he (y : ℕ → ℝ) :
      (∑ i ∈ range (k+1), y i) + (∑ j ∈ A, (1 - y j) / 2) =
      (∑ i ∈ range (k+1), w i * y i) + ∑ _j ∈ A, (1:ℝ)/2 := by
    have aux (i : ℕ) : w i * y i = y i - (if i ∈ A then y i / 2 else 0) := by
      unfold w
      split <;> ring
    simp only [aux,sum_sub_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr ha,
      sub_div]
    ring
  unfold caterpillarCost
  rw [he p,he (fun i => f i + g i)]
  exact add_le_add (hr.weighted_lower hw) le_rfl

theorem weighted_left_charge (hr : CaterpillarRows k f g) (s : ℕ → Choice) :
    (∑ i ∈ range (k+1), p i) + ((H k s).card : ℝ) / 8 ≤
      caterpillarCost k f g + ∑ j ∈ H k s, (1 - (f j + g j))/2 := by
  have hsub : H k s ⊆ range (k+1) :=
    (filter_subset _ _).trans ((erase_subset _ _).trans (range_mono (Nat.le_succ k)))
  refine le_trans (add_le_add le_rfl ?_) (discounted_charge hr hsub)
  have hc : ∑ _j ∈ H k s, (1:ℝ)/8 ≤ ∑ j ∈ H k s, (1 - p j) / 2 := by
    apply sum_le_sum
    intro j hj
    have hj0 := (mem_erase.mp (mem_filter.mp hj).1).1
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    linarith only [(p_bounds i).1,p_succ i]
  rw [sum_const,nsmul_eq_mul] at hc
  linarith only [hc]

theorem weighted_site_bound {v : Fin 3 → ℝ} {x : ℕ → Table}
    (hk : 2 ≤ k) (hr : Rows k s f g v x) :
    fractionalCost k - 3 * (D k s).card + ((H k s).card : ℝ) / 8 -
      ((W k s).card : ℝ) / 2 ≤ total k s f g v x := by
  have b := weighted_left_charge hr.tree s
  have c := triangle_lower hr.first
  have ha := sum_le_sum (s := sites k) fun j hj => site_lower (hr.later j hj)
  rw [sum_sub_distrib,sum_add_distrib,sum_sub_distrib,
    ← sum_filter,← sum_filter,← sum_filter] at ha
  change (∑ _j ∈ sites k, (9:ℝ)/2) - (∑ _j ∈ D k s, (3:ℝ)) +
      (∑ j ∈ H k s, (1-(f j+g j))/2) - (∑ _j ∈ W k s, (1:ℝ)/2) ≤ _ at ha
  simp only [sum_const,nsmul_eq_mul,card_sites (by omega : 1 ≤ k),
    Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one] at ha
  unfold total
  rw [← fractional_formula (by omega : 1 ≤ k),Nat.cast_sub (by omega : 2 ≤ 3*k),
    Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat]
  linarith only [ha,b,c]

namespace Graph
open Expanded

/-- The weighted lower bound holds for every LP vector on the modified
matching instance. -/
theorem weighted_lp_bound (hk : 2 ≤ k) {y : Paid k s → ℝ}
    (hy : (network k s).LPFeasible y) :
    fractionalCost k - 3 * (D k s).card + ((H k s).card : ℝ) / 8 -
      ((W k s).card : ℝ) / 2 ≤ ∑ e, y e := by
  obtain ⟨f,g,v,x,rfl,hg⟩ := unpack y
  rw [pack_cost f g v x hk hg]
  exact weighted_site_bound hk (projection hk (feasible f g v x hg hy))

/-- The selected support has the advertised cardinality. The only cut
argument needed here is the topological proof for the reduced purchase,
lifted in Expanded.purchased_feasible. -/
theorem prefix_purchase (hk : 2 ≤ k) (s : ℕ → Choice) :
    ∃ P : Finset (Paid k s), (network k s).Feasible P ∧ P.card = count k s := by
  let y : Paid k s → ℝ :=
    pack (buyF k s) (buyG k s) Expanded.star (fun j => select (s j))
  have hb (e) : y e = 0 ∨ y e = 1 := pack_binary _ _ _ _ (binary k s) e
  have hf := purchased_feasible hk s
  have hy : (network k s).LPFeasible y := by
    refine ⟨?_,(bounds_iff _ _ _ _).mpr hf.1⟩
    intro e
    rcases hb e with h|h <;> rw [h] <;> norm_num
  refine ⟨_,(network k s).support_feasible hy,?_⟩
  have hs : ((univ.filter (fun e => 0 < y e)).card : ℝ) = ∑ e, y e := by
    rw [← sum_boole]
    apply sum_congr rfl
    intro e _
    rcases hb e with h|h <;> simp [h]
  rw [show (∑ e, y e) = count k s from (pack_cost _ _ _ _ hk hf.2.1).trans (cost_eq k s)] at hs
  exact_mod_cast hs

/-- The explicit deficit bound holds for every LP competitor, with any
purchase at least as economical as the construction. -/
theorem weighted_deficit (hk : 2 ≤ k) {y : Paid k s → ℝ}
    (hy : (network k s).LPFeasible y) {n : ℕ} (hn : n ≤ count k s) :
    13/4 * ((H k s).card : ℝ) + 8 * (W k s).card ≤
      31 * ((integralCost k : ℝ) - n) - 42 * (fractionalCost k - ∑ e, y e) := by
  have hi : (n : ℝ) + 4*(D k s).card + (W k s).card ≤ integralCost k := by
    exact_mod_cast (show n + 4*(D k s).card + (W k s).card ≤ integralCost k by
      have := integral_count hk s
      omega)
  have hd : ((D k s).card : ℝ) ≤ (H k s).card + (W k s).card := by
    exact_mod_cast removed_le k s
  linarith only [hi,hd,weighted_lp_bound hk hy]

theorem weighted_ratio (hk : 2 ≤ k) {y : Paid k s → ℝ}
    (hy : (network k s).LPFeasible y) {n : ℕ} (hn : n ≤ count k s) :
    0 < (∑ e, y e) ∧ (n : ℝ) / (∑ e, y e) ≤ ratio k ∧
      ((H k s ∪ W k s).Nonempty → (n : ℝ) / (∑ e, y e) < ratio k) := by
  have h := weighted_deficit hk hy hn
  have hh : (0 : ℝ) ≤ (H k s).card := Nat.cast_nonneg _
  have hw : (0 : ℝ) ≤ (W k s).card := Nat.cast_nonneg _
  have io : 0 < (integralCost k : ℝ) :=
    Nat.cast_pos.mpr (by unfold integralCost; omega)
  have le : (n : ℝ) ≤ integralCost k :=
    Nat.cast_le.mpr (by have := integral_count hk s; omega)
  have hs := old_strict hk
  have hp : 0 < ∑ e, y e := by linarith only [Nat.cast_nonneg (α := ℝ) n,h,hh,hw,hs]
  have hm := mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr hs.le)
  have hl := mul_le_mul_of_nonneg_right h io.le
  have lo := fractionalCost_pos (by omega : 1 ≤ k)
  refine ⟨hp,(div_le_div_iff₀ hp lo).mpr ?_,?_⟩
  · linarith only [hm,hl,mul_nonneg hh io.le,mul_nonneg hw io.le]
  rintro ⟨j,hj⟩
  apply (div_lt_div_iff₀ hp lo).mpr
  rcases mem_union.mp hj with hH | hW
  · have hh' : (0 : ℝ) < (H k s).card := Nat.cast_pos.mpr (card_pos.mpr ⟨_,hH⟩)
    linarith only [hm,hl,mul_pos hh' io,mul_nonneg hw io.le]
  · have hw' : (0 : ℝ) < (W k s).card := Nat.cast_pos.mpr (card_pos.mpr ⟨_,hW⟩)
    linarith only [hm,hl,mul_nonneg hh io.le,mul_pos hw' io]

/-- Comparison of the attained optima in Appendix G, with the explicit
deficit bound as well as the strict finite-ratio comparison. -/
theorem weighted_optima (hk : 2 ≤ k) (s : ℕ → Choice) :
    ∃ P x, (network k s).Feasible P ∧ (network k s).LPFeasible x ∧
      (∀ Q, (network k s).Feasible Q → P.card ≤ Q.card) ∧
      (∀ y, (network k s).LPFeasible y → (∑ e, x e) ≤ ∑ e, y e) ∧
      (13/4 * ((H k s).card : ℝ) + 8 * (W k s).card ≤
        31 * ((integralCost k : ℝ) - P.card) - 42 * (fractionalCost k - ∑ e, x e)) ∧
      0 < (∑ e, x e) ∧ (P.card : ℝ) / (∑ e, x e) ≤ ratio k ∧
      ((H k s ∪ W k s).Nonempty → (P.card : ℝ) / (∑ e, x e) < ratio k) := by
  obtain ⟨Q,hQ,hc⟩ := prefix_purchase hk s
  have hf : (network k s).Feasible univ := by
    intro S hS
    exact (hQ S hS).trans (Nat.add_le_add_left (card_le_card
      (inter_subset_inter_left (subset_univ Q))) _)
  obtain ⟨P,hP,hmin⟩ := integral_min _ hf
  obtain ⟨x,hx,hopt⟩ := lp_min _ hf
  have hn := (hmin Q hQ).trans hc.le
  exact ⟨P,x,hP,hx,hmin,hopt,weighted_deficit hk hx hn,weighted_ratio hk hx hn⟩

end Graph
end MAP.Attachment
