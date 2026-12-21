/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.RevAppCycles
public import MAP.CycleShort
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Appendix F: one join comparison and a simultaneous bound

The free price is 4 - 4q and each external link e costs 4 - 2q - z e.
For q = 1/(k+1), the packing counts cycles on at most k pairs.
-/

@[expose] public section
noncomputable section
namespace MAP.CycleJoin

open Finset Cslib.Multigraph

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq F] [DecidableEq E] (G : Network V F E)

/-- Pass from the join cost comparison to the sum over active components. -/
private theorem price_comparison (z : E → ℝ) (q : ℝ) (J : Finset (F ⊕ E))
    (hp : ∀ v, (incidence G.free v).card = 1) (hz : ∀ e, 0 ≤ z e)
    (hj : Join.IsJoin (ends G) univ J) (hn : Fintype.card F ≤ J.card)
    (hc : (∑ i ∈ J, price z (4-4*q) (2*q) i) ≤
        ∑ i, price z (4-4*q) (2*q) i * capacity G z i) :
    (∑ i ∈ active G J, priceChange q (omitted G J (vertices G J i))
      (surplus G J (vertices G J i)) (∑ e ∈ paid G J (vertices G J i), z e)) ≤
      (4-4*q)/3 * ((∑ e, z e) - Fintype.card F) +
      (2*q)/3 * (∑ e ∈ external G z, z e) - (∑ e ∈ external G z, z e ^ 2) / 3 := by
  let c (i : cls G J) := priceChange q (omitted G J (vertices G J i))
    (surplus G J (vertices G J i)) (∑ e ∈ paid G J (vertices G J i), z e)
  have he : (∑ i ∈ active G J, c i) = ∑ i, c i := by
    refine sum_subset (subset_univ _) ?_
    intro i hi h
    have hz' : paid G J (vertices G J i) = ∅ :=
      not_nonempty_iff_eq_empty.mp (fun h' => h (mem_filter.mpr ⟨hi,h'⟩))
    have hh := (piece G J i).paid_count G J _ hp hj
    rw [hz',card_empty,eq_comm,Nat.add_eq_zero_iff] at hh
    simp [c,priceChange,hz',hh.1,hh.2]
  change (∑ i ∈ active G J, c i) ≤ _
  rw [he]
  simp only [c,priceChange,sum_sub_distrib,sum_add_distrib,div_eq_mul_inv,← sum_mul,← mul_sum,
    ← Nat.cast_sum,sum_surplus G J hp hj,sum_omitted,sum_paid_mass]
  linarith only [compare G z (4-4*q) (2*q) hz J hn hc]

/-- Accounting after the join and the ear construction. -/
private theorem finish_price {q I U L m W Z B D S H : ℝ}
    (hq : q ≤ 1/7)
    (hbuy : I ≤ 3/2*U + B)
    (hs : B ≤ D + S * (8/9 - 3*q) + Z / 3)
    (hj : D ≤ (4-4*q)/3 * (U - m) + W)
    (hr : W + Z / 3 ≤ -((1 - 6*q)*m + 1)/9)
    (hu : U ≤ L) (hh : S ≤ H) :
    I ≤ 3/2*L - ((1 - 6*q)*m + 1)/9 + (4-4*q)/3*(L-m) + (8/9 - 3*q)*H := by
  have he := mul_le_mul_of_nonneg_left hu (show 0 ≤ (4-4*q)/3 by linarith only [hq])
  have hv := mul_le_mul_of_nonneg_left hh (show 0 ≤ 8/9 - 3*q by linarith only [hq])
  linarith only [hbuy,hs,hj,hr,hu,he,hv]

variable (x : E → ℝ)

set_option maxHeartbeats 1400000 in
/-- Uniform estimate before specializing to six and eight pairs. -/
theorem packing_bound {k : ℕ} {q : ℝ} (hq : 1/9 ≤ q) (hq' : q ≤ 1/7)
    (hk : 1 ≤ q * ((k : ℝ) + 1)) (hp : ∀ v, (incidence G.free v).card = 1)
    (hn : 2 ≤ Fintype.card F) (hx : G.LPFeasible x) :
    ∃ Q, G.Feasible Q ∧
      (Q.card : ℝ) ≤ 3/2 * (∑ e, x e) - ((1 - 6*q)*Fintype.card F + 1)/9 +
        (4-4*q)/3 * ((∑ e, x e) - Fintype.card F) + (8/9 - 3*q)*packing G x k := by
  obtain ⟨z,hz,hb,hsub,hle,_,hr⟩ := reduce G x hp hn hx
  obtain ⟨J,hj,hs,_,ht,hcard,hc⟩ := minimum_join G z hp hz hb (4-4*q) (2*q)
    (by linarith only [hq']) (by linarith only [hq'])
  have hz0 := fun e => (hz e).1
  obtain ⟨Q,hQ,hcost⟩ := buy_bound G z J (perfect_instance G x hp hn hx) hp hz0 hb hj (active G J)
  have hs' : J.toRight ⊆ external G x := by
    intro e he
    obtain ⟨hz',hn'⟩ := (mem_external G z).mp (hs he)
    exact (mem_external G x).mpr ⟨hsub e hz',hn'⟩
  have hf := sum_price hq hq' hk z (external G z) (active G J)
    (fun i => paid G J (vertices G J i)) (fun i => omitted G J (vertices G J i))
    (fun i => surplus G J (vertices G J i))
    (fun _ _ _ he => hs (mem_inside.mp he).1) (fun _ _ _ _ h => paid_disjoint G J h)
    (fun i _ => (piece G J i).paid_count G J _ hp hj)
    (fun i hi => (piece G J i).omitted_pos G J _ hp hj ht (mem_filter.mp hi).2)
    (fun i hi hd => (alternating G J _ z hp hj hs (piece G J i) (mem_filter.mp hi).2 hd).2.2)
  have hc' := price_comparison G z q J hp hz0 hj hcard hc
  rw [sub_eq_add_neg,add_assoc] at hc'
  have hr' := price_saving hq' z (external G z) _ hr (external_mass G z hp hz0 hb hn)
  rw [sub_eq_add_neg] at hr'
  exact ⟨Q,hQ,finish_price hq' hcost hf hc' hr' hle (Nat.cast_le.mpr (from_join G x k J hp hj hs'))⟩

/-- A single feasible solution meets both bounds in the revised statement. -/
theorem simultaneous_bound (hp : ∀ v, (incidence G.free v).card = 1)
    (hn : 2 ≤ Fintype.card F) (hx : G.LPFeasible x) :
    ∃ Q, G.Feasible Q ∧
      (Q.card : ℝ) ≤ min
        (3/2 * (∑ e, x e) - ((Fintype.card F : ℝ) + 7)/63 +
          8/7 * ((∑ e, x e) - Fintype.card F) + 29/63 * packing G x 6)
        (3/2 * (∑ e, x e) - ((Fintype.card F : ℝ) + 3)/27 +
          32/27 * ((∑ e, x e) - Fintype.card F) + 5/9 * packing G x 8) := by
  obtain ⟨P,hP,h₆⟩ := packing_bound G x (k := 6) (q := 1/7)
    (by norm_num) le_rfl (by norm_num) hp hn hx
  obtain ⟨Q,hQ,h₈⟩ := packing_bound G x (k := 8) (q := 1/9)
    le_rfl (by norm_num) (by norm_num) hp hn hx
  rcases le_total (P.card : ℝ) Q.card with h | h
  · exact ⟨P,hP,le_min (by linarith only [h₆]) (by linarith only [h,h₈])⟩
  · exact ⟨Q,hQ,le_min (by linarith only [h,h₆]) (by linarith only [h₈])⟩

end MAP.CycleJoin
