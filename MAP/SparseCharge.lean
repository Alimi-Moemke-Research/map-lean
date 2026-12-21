/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.SparseChargeCount
import MAP.ForestPaths
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Charging large and medium labels to their endpoints

In units of one sixth, a large incidence costs three and a medium
incidence costs two. Each vertex receives eight units less four per
free incidence. The remaining terms account for support degree above
two, low-degree irregular vertices, and the excess of the singleton cut.
-/

@[expose] public section
noncomputable section
namespace MAP.Sparse

open Finset Cslib.Multigraph

/-- At small excess, a vertex of degree at least three fits the ordinary
degree allowance. In the matched case one large incidence leaves room
for at most one medium incidence. -/
private theorem small_excess_charge {l b d f : ℕ} {e t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 4)
    (hdeg : l + b ≤ d) (hd : 3 ≤ d) (hf : f ≤ 1)
    (hmass : (f : ℝ) + l * (1 - t) + b * t ≤ 2 + e) (he : e < t) :
    3 * l + 2 * b + 4 * f ≤ 8 + 2 * (d - 2) := by
  have hb : 0 ≤ (b : ℝ) * t := mul_nonneg (Nat.cast_nonneg _) ht.le
  have ht1 : 0 ≤ 1 - t := by linarith
  by_cases h : f = 0
  · have hl : l ≤ 2 := by
      by_contra ht2
      have h3 : (3 : ℝ) ≤ l := by exact_mod_cast (show 3 ≤ l by omega)
      linarith only [hmass,he,ht',hb,mul_le_mul_of_nonneg_right h3 ht1,Nat.cast_nonneg (α := ℝ) f]
    omega
  have hf1 : (f : ℝ) = 1 := by exact_mod_cast (show f = 1 by omega)
  have hl : l ≤ 1 := by
    by_contra ht2
    have h2 : (2 : ℝ) ≤ l := by exact_mod_cast (show 2 ≤ l by omega)
    linarith only [hmass,he,ht',hb,hf1,mul_le_mul_of_nonneg_right h2 ht1]
  by_cases h0 : l = 0
  · omega
  have hl1 : (l : ℝ) = 1 := by exact_mod_cast (show l = 1 by omega)
  rw [hl1,hf1] at hmass
  have hb1 : b ≤ 1 := by
    by_contra h2
    have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast (show 2 ≤ b by omega)
    linarith only [hmass,he,mul_le_mul_of_nonneg_right hb2 ht.le]
  omega

/-- Once the excess reaches the threshold, it pays for the surcharge
on every large incidence. -/
private theorem large_excess_charge {l b f : ℕ} {e t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 4)
    (hmass : (f : ℝ) + l * (1 - t) + b * t ≤ 2 + e) (he : t ≤ e) :
    (l : ℝ) ≤ 3 * e / t := by
  rw [le_div_iff₀ ht]
  by_cases hl : l ≤ 3
  · have h3 : (l : ℝ) ≤ 3 := by exact_mod_cast hl
    linarith only [he,mul_le_mul_of_nonneg_right h3 ht.le]
  have h4 : (4 : ℝ) ≤ l := by exact_mod_cast (show 4 ≤ l by omega)
  have hb : 0 ≤ (b : ℝ) * t := mul_nonneg (Nat.cast_nonneg _) ht.le
  have hx := mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg (α := ℝ) l)
  have hf : 0 ≤ (f : ℝ) := Nat.cast_nonneg _
  linarith only [h4,hb,hx,hf,hmass]

private theorem scalar_charge {l b d f n : ℕ} {e t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 4)
    (hdeg : l + b ≤ d) (hf : f ≤ 1)
    (hmass : (f : ℝ) + l * (1 - t) + b * t ≤ 2 + e) (he : 0 ≤ e)
    (hreg : d ≤ 2 → n = 0 → 3 * l + 2 * b + 4 * f ≤ 8) :
    3 * (l : ℝ) + 2 * b + 4 * f ≤ 8 + 2 * ((d - 2 : ℕ) : ℝ) + 2 * n + 3 * e / t := by
  have int_bound (h : 3 * l + 2 * b + 4 * f ≤ 8 + 2 * (d - 2) + 2 * n) :
      3 * (l : ℝ) + 2 * b + 4 * f ≤ 8 + 2 * ((d - 2 : ℕ) : ℝ) + 2 * n + 3 * e / t := by
    refine le_trans ?_ (le_add_of_nonneg_right (div_nonneg (by linarith : 0 ≤ 3 * e) ht.le))
    exact_mod_cast h
  by_cases hd : d ≤ 2
  · apply int_bound
    by_cases hn : n = 0
    · have := hreg hd hn
      omega
    omega
  by_cases h : e < t
  · apply int_bound
    have := small_excess_charge ht ht' hdeg (by omega) hf hmass h
    omega
  have hl := large_excess_charge ht ht' hmass (le_of_not_gt h)
  have hc : 2 * (l : ℝ) + 2 * b + 4 * f ≤ 8 + 2 * ((d - 2 : ℕ) : ℝ) + 2 * n := by
    exact_mod_cast (show 2 * l + 2 * b + 4 * f ≤ 8 + 2 * (d - 2) + 2 * n by omega)
  linarith only [hl,hc]

variable {V F E : Type} [Fintype F] [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E]
    (G : Network V F E) (x : E → ℝ) (t : ℝ)

omit [Fintype F] [Fintype V] in
private theorem classes_disjoint (v : V) :
    Disjoint (incidence G.paid v ∩ large x t) (incidence G.paid v ∩ medium x t) := by
  refine disjoint_left.mpr ?_
  intro e he hf
  exact ((mem_filter.mp (mem_inter.mp hf).2).2.2).not_ge (mem_filter.mp (mem_inter.mp he).2).2

omit [Fintype F] [Fintype V] in
theorem classes_degree_le (ht : 0 < t) (ht' : t ≤ 1 / 4) (v : V) :
    count G (large x t) v + count G (medium x t) v ≤ degree G x v := by
  unfold count degree
  rw [← card_union_of_disjoint (classes_disjoint G x t v)]
  apply card_le_card
  intro e he
  rcases mem_union.mp he with h|h
  · have := (mem_filter.mp (mem_inter.mp h).2).2
    exact mem_filter.mpr ⟨(mem_inter.mp h).1,by linarith⟩
  · exact mem_filter.mpr ⟨(mem_inter.mp h).1,ht.trans_le (mem_filter.mp (mem_inter.mp h).2).2.1⟩

theorem classes_mass_le (hx : ∀ i, 0 ≤ x i) (v : V) :
    ((incidence G.free v).card : ℝ) + count G (large x t) v * (1 - t) +
      count G (medium x t) v * t ≤ 2 + G.excess x v := by
  let L := incidence G.paid v ∩ large x t
  let B := incidence G.paid v ∩ medium x t
  have hl : (L.card : ℝ) * (1 - t) ≤ ∑ e ∈ L, x e := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun _ he => (mem_filter.mp (mem_inter.mp he).2).2
  have hb : (B.card : ℝ) * t ≤ ∑ e ∈ B, x e := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun _ he => (mem_filter.mp (mem_inter.mp he).2).2.1
  have hsum : (∑ e ∈ L ∪ B, x e) ≤ ∑ e ∈ incidence G.paid v, x e :=
    sum_le_sum_of_subset_of_nonneg (union_subset inter_subset_left inter_subset_left)
      (fun e _ _ => hx e)
  rw [sum_union (classes_disjoint G x t v)] at hsum
  rw [Network.excess,Forest.singleton_cut G.free G.free_loopless,
    Forest.singleton_cut G.paid G.paid_loopless]
  change ((incidence G.free v).card : ℝ) + L.card * (1 - t) + B.card * t ≤ _
  linarith only [hl,hb,hsum]

private def lowIrregular (v : V) : ℕ :=
  if v ∈ (irregular G x t).filter (fun w => degree G x w ≤ 2) then 1 else 0

private theorem sum_lowIrregular :
    (∑ v, (lowIrregular G x t v : ℝ)) = N G x t := by
  simp [lowIrregular,N]

private theorem vertex_charge (hi : G.IsInstance) (hx : G.LPFeasible x)
    (ht : 0 < t) (ht' : t ≤ 1 / 4) (v : V) :
    3 * (count G (large x t) v : ℝ) + 2 * count G (medium x t) v +
      4 * (incidence G.free v).card ≤
    8 + 2 * ((degree G x v - 2 : ℕ) : ℝ) + 2 * lowIrregular G x t v +
      3 * G.excess x v / t := by
  refine scalar_charge ht ht' (classes_degree_le G x t ht ht' v) (hi.2.1 v)
    (classes_mass_le G x t (fun i => (hx.1 i).1) v) (G.excess_nonneg hi.1 hx.2 v) ?_
  intro hd hn
  have hr : Regular G x t v := by
    by_contra h
    have hm : v ∈ (irregular G x t).filter (fun w => degree G x w ≤ 2) :=
      mem_filter.mpr ⟨(mem_irregular G x t).mpr h,hd⟩
    rw [lowIrregular,ite_eq_left hm] at hn
    exact Nat.one_ne_zero hn
  obtain ⟨_,hr⟩ := hr
  omega

/-- The incidence estimate of Appendix D. Every large or medium label is
counted at both endpoints, and each unit of vertex excess is used once. -/
theorem charge_bound (hi : G.IsInstance) (hx : G.LPFeasible x)
    (ht : 0 < t) (ht' : t ≤ 1 / 4) :
    ((large x t).card : ℝ) + 2 * ((medium x t).card : ℝ) / 3 ≤
      4 * (m G : ℝ) / 3 + ((P G x : ℝ) + (N G x t : ℝ)) / 3 + excess G x / t := by
  have he := sum_le_sum (s := univ) (fun v _ => vertex_charge G x t hi hx ht ht' v)
  have hp : (∑ v, ((degree G x v - 2 : ℕ) : ℝ)) = (P G x : ℝ) := by
    rw [P,Nat.cast_sum]
  simp only [sum_add_distrib,div_eq_mul_inv,← sum_mul,← mul_sum,sum_count,sum_free_incidence,hp,
    sum_lowIrregular,sum_vertex_excess G x hi.2.1,sum_const,card_univ,nsmul_eq_mul] at he
  rw [m_cast G hi.2.1]
  rw [← div_eq_mul_inv,mul_div_assoc,mul_div_assoc (2 : ℝ) (excess G x) t] at he
  linarith only [he]

end MAP.Sparse
