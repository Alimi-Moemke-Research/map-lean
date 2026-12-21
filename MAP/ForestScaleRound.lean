/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.ForestCopies
public import MAP.ForestBudget
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One scale of the forest rounding procedure

At a terminal link with fractional part a after scaling, reserve the
next unit if a is at least one half. Otherwise offer just a in one layer.
At a link incident to an internal vertex, all layers are optional and
the price includes the possible cost of restoring the two endpoints.
-/

@[expose] public section
namespace MAP.Forest

open Finset MAP.ForestScales

private theorem terminal_offer {r : ℕ} (hr : 1 ≤ r) {x : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) :
    ∃ (j : ℕ) (z : Fin r → ℝ), (∀ i, 0 ≤ z i ∧ z i ≤ 1) ∧
      j + (univ.filter fun i => 0 < z i).card ≤ r ∧
      r * x ≤ j + ∑ i, z i ∧
      (3 / (2 * (r : ℝ))) * (j + 2 * ∑ i, z i) = 3/2 * x + charge r x := by
  let t := (r : ℝ) * x
  let j := ⌊t⌋.toNat
  let a := Int.fract t
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have ht : 0 ≤ t := mul_nonneg hr'.le hx.1
  have ht' : t ≤ r := mul_le_of_le_one_right hr'.le hx.2
  have hj : (j : ℝ) = ⌊t⌋ := by
    exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr ht)
  have he : (j : ℝ) + a = t := by
    rw [hj,← Int.self_sub_fract]
    exact sub_add_cancel _ _
  have ha : 0 ≤ a := Int.fract_nonneg _
  have ha' : a < 1 := Int.fract_lt_one _
  have room (h : 0 < a) : j + 1 ≤ r := by
    exact Nat.succ_le_of_lt (by exact_mod_cast (show (j : ℝ) < r by linarith only [he,h,ht']))
  have price : (3 / (2 * (r : ℝ))) * (j + min 1 (2 * a)) = 3/2 * x + charge r x := by
    rw [hj,show a = Int.fract t from rfl, reservation_identity]
    unfold charge t
    rw [mul_add]
    congr 1
    field_simp
  by_cases h : 1 ≤ 2 * a
  · rw [min_eq_left h] at price
    refine ⟨j+1,fun _ => 0,fun _ => ⟨le_rfl,zero_le_one⟩,?_,?_,?_⟩
    · simpa using room (by linarith only [h])
    · change t ≤ _
      simp only [sum_const_zero,add_zero,Nat.cast_add,Nat.cast_one]
      linarith only [ha',he]
    · simpa using price
  · have h' := le_of_not_ge h
    rw [min_eq_right h'] at price
    let i₀ : Fin r := ⟨0,hr⟩
    let z (i : Fin r) := if i = i₀ then a else 0
    have hz : (∑ i, z i) = a := by simp [z]
    refine ⟨j,z,?_,?_,?_,?_⟩
    · intro i
      unfold z
      split
      · exact ⟨ha,ha'.le⟩
      · exact ⟨le_rfl,zero_le_one⟩
    · by_cases hp : 0 < a
      · have hb : (univ.filter fun i => 0 < z i) ⊆ {i₀} := by
          intro i hi
          by_contra hn
          have := (mem_filter.mp hi).2
          simp [z,show i ≠ i₀ from mt mem_singleton.mpr hn] at this
        exact (Nat.add_le_add_left ((card_le_card hb).trans (card_singleton _).le) j).trans (room hp)
      · have hz' : a = 0 := le_antisymm (le_of_not_gt hp) ha
        have hj' : j ≤ r := by
          exact_mod_cast (show (j : ℝ) ≤ r by linarith only [he,ht',ha])
        simpa [z,hz'] using hj'
    · rw [hz]
      exact he.ge
    · rwa [hz]

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq E] {G : Network V F E} {x : E → ℝ} {r : ℕ}

noncomputable def price (G : Network V F E) (r : ℕ) (e : E) : ℝ :=
  3 / (2 * (r : ℝ)) + (thinEnds G e).card

private noncomputable def offerCost (G : Network V F E) (x : E → ℝ) (r : ℕ) (e : E) : ℝ :=
  if e ∈ terminalLinks G then 3/2 * x e + charge r (x e)
  else 3 * x e + 2 * r * (((thinEnds G e).card : ℝ) * x e)

private theorem offers (G : Network V F E)
    (hr : 1 ≤ r) (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1) (e : E) :
    ∃ (j : ℕ) (z : Fin r → ℝ), (∀ i, 0 ≤ z i ∧ z i ≤ 1) ∧
      j + (univ.filter fun i => 0 < z i).card ≤ r ∧
      r * x e ≤ j + ∑ i, z i ∧
      price G r e * (j + 2 * ∑ i, z i) = offerCost G x r e := by
  by_cases ht : e ∈ terminalLinks G
  · obtain ⟨j,z,hz,hbox,hdom,hprice⟩ := terminal_offer hr (hx e)
    have hthin : thinEnds G e = ∅ :=
      Subset.antisymm ((thinEnds_subset G e).trans (internalEnds_empty (G := G) (mem_filter.mp ht).2).subset) (empty_subset _)
    exact ⟨j,z,hz,hbox,hdom,by simpa [price,hthin,offerCost,ht] using hprice⟩
  · have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
    refine ⟨0,fun _ => x e,fun _ => hx e,?_,?_,?_⟩
    · simpa using card_le_univ (univ.filter fun _ : Fin r => 0 < x e)
    · simp [nsmul_eq_mul]
    · simp only [price,offerCost,ite_eq_right ht,Nat.cast_zero,zero_add,sum_const,nsmul_eq_mul,
        card_univ,Fintype.card_fin]
      field_simp

private theorem total_offers (G : Network V F E) (r : ℕ) (hx : ∀ e, 0 ≤ x e) :
    2 * branching G + ∑ e, offerCost G x r e ≤
      estimate x (terminalLinks G) (∑ e, x e) (branching G)
        (∑ e ∈ internalLinks G, x e) (internalMass G x) r := by
  let S := terminalLinks G
  let B := internalLinks G
  have split (f : E → ℝ) : ∑ e ∈ B, f e + ∑ e ∈ S, f e = ∑ e, f e :=
    sum_sdiff (subset_univ S)
  have he : ∑ e ∈ S, offerCost G x r e =
      3/2 * (∑ e ∈ S, x e) + ∑ e ∈ S, charge r (x e) := by
    rw [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun e he => ite_eq_left he
  have hb : ∑ e ∈ B, offerCost G x r e = 3 * (∑ e ∈ B, x e) +
      2 * r * (∑ e ∈ B, ((thinEnds G e).card : ℝ) * x e) := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun e he => ite_eq_right (mem_sdiff.mp he).2
  rw [← split,he,hb]
  have h := mul_le_mul_of_nonneg_left (endpoint_budget (G := G) hx)
    (show (0 : ℝ) ≤ 2 * r by positivity)
  unfold estimate
  unfold B S at *
  linarith only [h,split x]

/-- At every positive scale there exists an actual feasible set meeting
the numerical estimate used in the two-scale bound. -/
theorem IsForest.single_scale (h : IsForest G) (n : 2 ≤ Fintype.card V)
    (hx : G.LPFeasible x) (hr : 1 ≤ r) :
    ∃ Q : Finset E, G.Feasible Q ∧
      (Q.card : ℝ) ≤ estimate x (terminalLinks G) (∑ e, x e) (branching G)
        (∑ e ∈ internalLinks G, x e) (internalMass G x) r := by
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  choose a z hz hbox hdom hcost using offers G hr hx.1
  have hp (e) : 0 < price G r e := by unfold price; positivity
  obtain ⟨m,hm,hprice⟩ := round_layers G r hx hr a z (price G r) hz hp hbox hdom
  obtain ⟨Q,hQ,hc⟩ := h.reduce n hm m (fun e he =>
    Nat.cast_pos.mp (pos_of_mul_pos_left (by rwa [← div_eq_mul_inv] :
      0 < (m e : ℝ) * (r : ℝ)⁻¹) (inv_nonneg.mpr hr'.le)))
  rw [sum_congr rfl (fun e _ => hcost e)] at hprice
  have he : (∑ e, price G r e * m e) = 3 / 2 * (∑ e, (m e : ℝ) / r) +
      ∑ e, ((thinEnds G e).card : ℝ) * m e := by
    rw [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    unfold price
    rw [add_mul]
    congr 1
    field_simp
  rw [he] at hprice
  exact ⟨Q,hQ,by
    linarith only [hprice,hc,total_offers G r (fun e => (hx.1 e).1)]⟩

end MAP.Forest
