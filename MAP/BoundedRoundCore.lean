/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.BoundedPrices
public import MAP.Jain
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted rounding at demands two and four

Both rounds use the weighted residual form of Jain's theorem. The first
buys coordinates at least one half. The second produces a half-integral
solution in which the promoted fractional labels have cost at most 4A.
The free labels are arbitrary throughout this reduction.
-/

@[expose] public section
noncomputable section
namespace MAP.BoundedPrices

open Finset MAP.BasicPoint Cslib.Multigraph Cslib.WeightedCut

variable {V F E : Type} [Fintype E] (x c : E → ℝ)

private theorem separate_sum (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1) (f : E → ℝ)
    (hz : ∀ e, x e = 0 → f e = 0) :
    (∑ e, f e) = (∑ e ∈ Half.ones x, f e) + ∑ e ∈ fractional x, f e := by
  rw [Half.ones,fractional,sum_filter,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  rcases (hx e).1.eq_or_lt with h | hp
  · norm_num [h.symm,hz e h.symm]
  rcases (hx e).2.eq_or_lt with h | h
  · norm_num [h]
  · simp [hp,h,h.ne]

theorem value_eq_cost (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1) :
    value (Half.ones x) (fractional x) x c = ∑ e, c e * x e := by
  rw [separate_sum x hx _ (fun e h => by rw [h,mul_zero]),value]
  congr 1
  refine sum_congr rfl fun e he => ?_
  rw [(Half.mem_ones x).mp he,mul_one]

variable [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F] [DecidableEq E]
    (G : Network V F E)

/-- The first graph-level bound from Jain rounding at demand two. -/
theorem first_round (hx : G.LPFeasible x) (hc : ∀ e, 0 < c e) :
    ∃ Q : Finset E, G.Feasible Q ∧
      (∑ e ∈ Q, c e) ≤ (∑ e ∈ Half.ones x, c e) +
        ∑ e ∈ fractional x, c e * min 1 (2 * x e) := by
  let B := univ.filter fun e => 1/2 ≤ x e
  let r (e : E) : ℕ := if e ∈ B then 1 else 0
  let z (e : E) := if e ∈ B then 0 else x e
  have hz (e : E) : 0 ≤ z e ∧ z e ≤ 1 := by
    unfold z
    split
    · exact ⟨le_rfl,zero_le_one⟩
    · exact hx.1 e
  have hcut (S : Finset V) (hs : IsNonTrivialCut S) :
      ((2 : ℕ) : ℝ) ≤ (∑ _f ∈ edgeCut G.free S, ((1 : ℕ) : ℝ)) +
        (∑ e ∈ edgeCut G.paid S, (r e : ℝ)) + ∑ e ∈ edgeCut G.paid S, z e := by
    simp only [Nat.cast_ofNat,Nat.cast_one,sum_const,nsmul_eq_mul,mul_one,add_assoc,
      ← sum_add_distrib]
    refine (hx.2 S hs).trans (add_le_add le_rfl (sum_le_sum fun e _ => ?_))
    by_cases h : e ∈ B <;> simp [r,z,h,(hx.1 e).2]
  obtain ⟨P,hp,hcost,hk⟩ :=
    (Residual.jain 2).reserve G (fun _ => 1) r z c hz hcut hc
  have hd : Disjoint B P := by
    refine disjoint_left.mpr fun e he he' => ?_
    have h := hp e he'
    simp [z,he] at h
  refine ⟨B ∪ P,?_,?_⟩
  · intro S hs
    have h := hk S hs
    simp only [r,sum_const,smul_eq_mul,mul_one,sum_boole,Nat.cast_id,filter_mem_eq_inter] at h
    rw [inter_union_distrib_left,card_union_of_disjoint
      (hd.mono inter_subset_right inter_subset_right)]
    rwa [← add_assoc]
  · rw [sum_union hd]
    have he (e : E) : (if e ∈ B then c e else 0) + 2 * (c e * z e) =
        c e * min 1 (2 * x e) := by
      by_cases h : 1/2 ≤ x e
      · simp only [B,z,mem_filter,mem_univ,true_and,h,↓reduceIte,min_eq_left (show 1 ≤ 2*x e by linarith)]; ring
      · simp only [B,z,mem_filter,mem_univ,true_and,h,↓reduceIte,min_eq_right (show 2*x e ≤ 1 by linarith)]
        ring
    calc
      _ ≤ (∑ e ∈ B, c e) + 2 * ∑ e, c e * z e := add_le_add le_rfl hcost
      _ = ∑ e, c e * min 1 (2 * x e) := by
        simp_rw [← he]
        rw [sum_add_distrib,sum_ite_mem,univ_inter,mul_sum]
      _ = _ := by
        rw [separate_sum x hx.1 _ (fun e h => by norm_num [h])]
        congr 1
        exact sum_congr rfl fun e he => by norm_num [(Half.mem_ones x).mp he]

def copies (e : E) : ℕ := if x e = 1 then 2 else if e ∈ fractional x then 1 else 0

def residual (e : E) : ℝ := if e ∈ fractional x then 2 * max (x e - 1/2) 0 else 0

def decoded (T : Finset E) (e : E) : ℝ :=
  ((copies x e : ℝ) + if e ∈ T then 1 else 0) / 2

private theorem reserve_bounds (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1) (e : E) :
    (0 ≤ residual x e ∧ residual x e ≤ 1) ∧
      2 * x e ≤ (copies x e : ℝ) + residual x e := by
  rcases (hx e).1.eq_or_lt with h | hp
  · norm_num [copies,residual,h.symm]
  rcases (hx e).2.eq_or_lt with h | h
  · norm_num [copies,residual,h]
  · simp only [copies,residual,mem_fractional,h.ne,ite_false,h,hp,true_and,ite_true,Nat.cast_one]
    rw [max_def]
    split <;> constructor <;> try constructor
    all_goals linarith

omit [DecidableEq F] in
private theorem reserve_cut (hx : G.LPFeasible x) (S : Finset V) (hs : IsNonTrivialCut S) :
    ((4 : ℕ) : ℝ) ≤ (∑ _f ∈ edgeCut G.free S, ((2 : ℕ) : ℝ)) +
      (∑ e ∈ edgeCut G.paid S, (copies x e : ℝ)) + ∑ e ∈ edgeCut G.paid S, residual x e := by
  have h := sum_le_sum (s := edgeCut G.paid S) fun e _ => (reserve_bounds x hx.1 e).2
  rw [← mul_sum,sum_add_distrib] at h
  simp only [Nat.cast_ofNat,sum_const,nsmul_eq_mul]
  linarith only [hx.2 S hs,h]

theorem decode_spec {T : Finset E} (ht : T ⊆ fractional x) :
    Half.HalfIntegral (decoded x T) ∧ Half.ones (decoded x T) = Half.ones x ∪ T ∧
      Half.halves (decoded x T) = fractional x \ T := by
  have he (e : E) : decoded x T e =
      if e ∈ Half.ones x ∪ T then 1 else if e ∈ fractional x \ T then 1/2 else 0 := by
    by_cases h : e ∈ T
    · have hnot := (mem_fractional.mp (ht h)).2.ne
      rw [decoded,copies,ite_eq_right hnot,ite_eq_left (ht h),ite_eq_left h,
        ite_eq_left (mem_union_right _ h)]
      norm_num
    by_cases h' : x e = 1
    · norm_num [decoded,copies,h',h]
    · simp only [decoded,copies,mem_union,Half.mem_ones,h',h,mem_sdiff,ite_false,
        not_false_eq_true,and_true,false_or]
      split <;> norm_num
  have hd : Disjoint (Half.ones x ∪ T) (fractional x \ T) := by
    refine disjoint_left.mpr fun e he he' => ?_
    have h := mem_sdiff.mp he'
    exact (mem_fractional.mp h.1).2.ne ((Half.mem_ones x).mp ((mem_union.mp he).resolve_right h.2))
  refine ⟨?_,?_,?_⟩
  · intro e
    rw [he e]
    split_ifs <;> simp
  · ext e
    rw [Half.mem_ones,he e]
    split_ifs <;> norm_num only <;> simp only [*]
  · ext e
    rw [Half.mem_halves,he e]
    by_cases h : e ∈ Half.ones x ∪ T
    · rw [ite_eq_left h]
      norm_num [disjoint_left.mp hd h]
    · rw [ite_eq_right h]
      split <;> norm_num only <;> simp only [*]

/-- At demand four, only strictly fractional labels may receive an extra
copy. Decoding the chosen copies gives a feasible vector on the original
label set. -/
theorem promotion_round (hx : G.LPFeasible x) (hc : ∀ e, 0 < c e) :
    ∃ T ⊆ fractional x, (∑ e ∈ T, c e) ≤ 4 * above (fractional x) x c ∧
      G.LPFeasible (decoded x T) := by
  obtain ⟨T,ht,hcost,hk⟩ := (Residual.jain 4).reserve G (fun _ => 2)
    (copies x) (residual x) c (fun e => (reserve_bounds x hx.1 e).1) (reserve_cut x G hx) hc
  have hsub : T ⊆ fractional x := by
    intro e he
    by_contra hn
    have := ht e he
    simp [residual,hn] at this
  refine ⟨T,hsub,hcost.trans_eq ?_,?_,?_⟩
  · unfold above residual
    simp only [mul_ite,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter]
    simp_rw [show ∀ e, c e * (2 * max (x e - 1/2) 0) = 2 * (c e * max (x e - 1/2) 0)
      from fun _ => by ring]
    rw [← mul_sum]
    ring
  · intro e
    rcases (decode_spec x hsub).1 e with h|h|h <;> norm_num [h]
  · intro S hs
    have hh : (4 : ℝ) ≤ (∑ _f ∈ edgeCut G.free S, (2 : ℝ)) +
        (∑ e ∈ edgeCut G.paid S, (copies x e : ℝ)) + (edgeCut G.paid S ∩ T).card := by
      exact_mod_cast hk S hs
    simp only [sum_const,nsmul_eq_mul] at hh
    simp only [decoded,div_eq_mul_inv,← sum_mul,sum_add_distrib,sum_boole,filter_mem_eq_inter]
    linarith only [hh]

/-- The weighted half-integral guarantee needed for the second output. -/
def HalfBound (G : Network V F E) (c : E → ℝ) : Prop :=
  ∀ y, G.LPFeasible y → Half.HalfIntegral y → ∃ Q : Finset E, G.Feasible Q ∧
    (∑ e ∈ Q, c e) ≤ (∑ e ∈ Half.ones y, c e) + 13/16 * ∑ e ∈ Half.halves y, c e

theorem second_round (hx : G.LPFeasible x) (hc : ∀ e, 0 < c e) (hhalf : HalfBound G c) :
    ∃ Q : Finset E, G.Feasible Q ∧ ∃ Z : ℝ, Z ≤ 4 * above (fractional x) x c ∧
      (∑ e ∈ Q, c e) ≤ (∑ e ∈ Half.ones x, c e) + Z +
        13/16 * ((∑ e ∈ fractional x, c e) - Z) := by
  obtain ⟨T,ht,hz,hy⟩ := promotion_round x c G hx hc
  obtain ⟨hh,hj,hd⟩ := decode_spec x ht
  obtain ⟨Q,hf,hb⟩ := hhalf (decoded x T) hy hh
  have hdis : Disjoint (Half.ones x) T :=
    disjoint_left.mpr fun _ h h' => (mem_fractional.mp (ht h')).2.ne ((Half.mem_ones x).mp h)
  rw [hj,hd,sum_union hdis,sum_sdiff_eq_sub ht] at hb
  exact ⟨Q,hf,_,hz,hb⟩

end MAP.BoundedPrices
