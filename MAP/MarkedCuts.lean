/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counting boundary blocks of marked cuts

Suppose the marked shores have pairwise disjoint sets of boundary
blocks. Each mark sees three blocks, is an unmatched singleton, or
charges excess greater than t to a boundary block. Even in the latter
two cases one block is occupied. These hypotheses and the two rounding
charges give finite estimates for the integral optimum and the support
excess. The graph-theoretic hypotheses are explicit inputs.
-/

@[expose] public section
namespace MAP.MarkedCuts

open Finset

/-- The cut of the other blocks of a shore forces excess at the block
that supplies two of the three medium contacts. -/
theorem several_blocks {t c E : ℝ} (hc : c < 1 - t / 2)
    (hcut : 2 ≤ 2 * c + E) : t < E := by
  linarith

/-- For a single matched pair the singleton cut at the poorer endpoint
forces enough internal paid mass. -/
theorem matched_pair {t c p E : ℝ} (hc : c < 1 - t / 2)
    (hs : 1 ≤ c + p) (hpair : 2 + 2 * p ≤ 2 + E) : t < E := by
  linarith

variable {B I : Type} [DecidableEq B] [DecidableEq I]
    (M : Finset B) (Z J : Finset I) (boundary : I → Finset B) (excess : B → ℝ)
    {t ξ : ℝ}

/-- The marks are Z and the singleton exceptions are J. Every boundary
block is in M. The inequality includes the block occupied by each
charged mark and by each singleton. -/
theorem count_marks (ht : 0 < t) (hJ : J ⊆ Z)
    (hsub : ∀ i ∈ Z, boundary i ⊆ M)
    (hdis : (Z : Set I).PairwiseDisjoint boundary)
    (hne : ∀ i ∈ Z, (boundary i).Nonempty)
    (hn : ∀ a ∈ M, 0 ≤ excess a)
    (hcost : (∑ a ∈ M, excess a) ≤ 2 * ξ)
    (hcharge : ∀ i ∈ Z, 3 ≤ (boundary i).card ∨ i ∈ J ∨ ∃ a ∈ boundary i, t < excess a) :
    (Z.card : ℝ) ≤ (M.card : ℝ) / 3 + 2 * J.card / 3 + 4 * ξ / (3 * t) := by
  have hp := div_nonneg (show (0 : ℝ) ≤ 2 by norm_num) ht.le
  have hpoint (i : I) (hi : i ∈ Z) : (3 : ℝ) ≤
      ((boundary i).card : ℝ) + 2 * (if i ∈ J then 1 else 0 : ℝ) +
        (2 / t) * (∑ a ∈ boundary i, excess a) := by
    have hex : ∀ a ∈ boundary i, 0 ≤ excess a := fun a ha => hn a (hsub i hi ha)
    have hpos := mul_nonneg hp (sum_nonneg hex)
    have h1 : (1 : ℝ) ≤ (boundary i).card := by
      exact_mod_cast (show 1 ≤ (boundary i).card from card_pos.mpr (hne i hi))
    have hj : (0 : ℝ) ≤ (if i ∈ J then 1 else 0 : ℝ) := by split <;> norm_num
    rcases hcharge i hi with h | h | ⟨a,ha,he⟩
    · have h3 : (3 : ℝ) ≤ (boundary i).card := by exact_mod_cast h
      linarith only [hpos,hj,h3]
    · simp only [h,↓reduceIte]
      linarith only [hpos,h1]
    · have he' := mul_le_mul_of_nonneg_left (he.le.trans (single_le_sum hex ha)) hp
      rw [div_mul_cancel₀ _ ht.ne'] at he'
      linarith only [h1,hj,he']
  have hs := sum_le_sum hpoint
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_add_distrib,← mul_sum,
    sum_boole,filter_mem_eq_inter,inter_eq_right.mpr hJ,← mul_sum,← sum_biUnion hdis,
    ← Nat.cast_sum,← card_biUnion hdis] at hs
  have hU := biUnion_subset.mpr hsub
  have hM : ((Z.biUnion boundary).card : ℝ) ≤ M.card := Nat.cast_le.mpr (card_le_card hU)
  have he := mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg hU (fun a ha _ => hn a ha)).trans hcost) hp
  rw [show 4 * ξ / (3 * t) = (2 / t) * (2 * ξ) / 3 by ring]
  linarith only [hs,hM,he]

/-- Combining the endpoint estimate and the two purchases. -/
theorem sparse_charge {m j z h b w P N u C : ℝ}
    (hmark : z ≤ m / 3 + 2 * j / 3 + 4 * ξ / (3 * t))
    (hend : h + 2 / 3 * b ≤ 4 / 3 * m + (P + N - u - j) / 3 + ξ / t)
    (hround : C ≤ h + 2 / 3 * b + z / 3 + 6 * w) :
    C ≤ 13 / 9 * m + (P + N - u) / 3 + 13 * ξ / (9 * t) + 6 * w - j / 9 := by
  rw [show 4 * ξ / (3 * t) = 4/3 * (ξ / t) by ring] at hmark
  rw [show 13 * ξ / (9 * t) = 13/9 * (ξ / t) by ring]
  linarith only [hmark,hend,hround]

/-- The original excess coefficient also follows from the refined one. -/
theorem sparse_charge_weaker {m j z h b w P N u C : ℝ}
    (hmark : z ≤ m / 3 + 2 * j / 3 + 2 * ξ / t)
    (hend : h + 2 / 3 * b ≤ 4 / 3 * m + (P + N - u - j) / 3 + ξ / t)
    (hround : C ≤ h + 2 / 3 * b + z / 3 + 6 * w) :
    C ≤ 13 / 9 * m + (P + N - u) / 3 + 5 * ξ / (3 * t) + 6 * w - j / 9 := by
  rw [show 2 * ξ / t = 2 * (ξ / t) by ring] at hmark
  rw [show 5 * ξ / (3 * t) = 5/3 * (ξ / t) by ring]
  linarith only [hmark,hend,hround]

/-- A finite form of the necessary support condition near factor 3/2.
The parameter δ is an additive shortfall from 3L/2. -/
theorem necessary_support {m j w P N u C L δ : ℝ}
    (hl : L = m + ξ) (hgap : 3 / 2 * L - δ ≤ C)
    (hcost : C ≤ 13 / 9 * m + (P + N - u) / 3 + 13 * ξ / (9 * t) + 6 * w - j / 9) :
    u + L / 6 + j / 3 + 13 / 3 * ξ -
      (3 * δ + N + 13 * ξ / (3 * t) + 18 * w) ≤ P := by
  rw [show 13 * ξ / (9 * t) = 13/9 * (ξ / t) by ring] at hcost
  rw [show 13 * ξ / (3 * t) = 13/3 * (ξ / t) by ring]
  linarith only [hl,hgap,hcost]

/-- Local endpoint accounting. The required paid incidence r is one
at a matched vertex and two at an unmatched vertex. The counts l, a, s
refer to large, medium, and small incidences, n to the exceptional
matched endpoint, and j to a marked unmatched singleton. -/
theorem endpoint_charge {r l a s n j : ℕ} {e : ℝ}
    (ht : 0 < t) (htop : t ≤ 1/4) (he : 0 ≤ e)
    (hr : r = 1 ∨ r = 2)
    (hinc : (l : ℝ) * (1 - t) + a * t ≤ r + e)
    (hN : r = 1 → l + a + s = 2 → 0 < l → s = 0 → 1 ≤ n)
    (hj : j ≤ 1) (hmark : 0 < j → r = 2 ∧ a = 3 ∧ l = 0) :
    (l : ℝ) / 2 + a / 3 ≤ (1 + (r : ℝ)) / 3 +
      (((l+a+s-2 : ℕ) : ℝ) + n - j) / 3 + e / (2 * t) := by
  let d := l+a+s-2
  have ha := mul_nonneg (Nat.cast_nonneg (α := ℝ) a) ht.le
  have hpos : 0 < 1 - t := by linarith only [htop]
  have hrr : (r : ℝ) ≤ 2 := by exact_mod_cast (show r ≤ 2 by omega)
  change _ ≤ _ + ((d : ℝ) + n - j) / 3 + _
  by_cases hsmall : e < t
  · have hl : l ≤ r := by
      by_contra hn
      have h₁ : (r : ℝ) + 1 ≤ l := by exact_mod_cast (show r + 1 ≤ l by omega)
      have h₂ := mul_le_mul_of_nonneg_right h₁ hpos.le
      linarith only [h₂,hinc,ha,hsmall,htop,mul_le_mul_of_nonneg_right hrr ht.le]
    have hm : r = 1 → l = 1 → a ≤ 1 := by
      intro hr' hl'
      by_contra hn
      have h₁ : (2 : ℝ) ≤ a := by exact_mod_cast (show 2 ≤ a by omega)
      rw [hr',hl',Nat.cast_one] at hinc
      linarith only [hinc,hsmall,mul_le_mul_of_nonneg_right h₁ ht.le]
    have hn : 3*l + 2*a + 2*j ≤ 2 + 2*r + 2*d + 2*n := by
      by_cases hj' : 0 < j
      · have := hmark hj'
        omega
      by_cases hr' : r = 1
      · by_cases hl' : l = 1
        · have := hm hr' hl'
          by_cases h : l + a + s = 2 ∧ s = 0
          · have := hN hr' h.1 (by omega) h.2
            omega
          omega
        omega
      omega
    have hc : 3*(l : ℝ) + 2*a + 2*j ≤ 2 + 2*r + 2*d + 2*n := by exact_mod_cast hn
    linarith only [hc,div_nonneg he (show 0 ≤ 2 * t by linarith only [ht])]
  · have hn : 3*l + 2*a + 2*j ≤ 2 + 2*r + 2*d + 2*n + l := by
      by_cases hj' : 0 < j
      · have := hmark hj'
        omega
      omega
    have hc : 3*(l : ℝ) + 2*a + 2*j ≤ 2 + 2*r + 2*d + 2*n + l := by exact_mod_cast hn
    have hl : (l : ℝ) ≤ 3 * e / t := by
      rw [le_div_iff₀ ht]
      apply le_of_mul_le_mul_right _ hpos
      linarith only [mul_le_mul_of_nonneg_right
        (show (l : ℝ) * (1 - t) ≤ 2 + e by linarith only [hinc,ha,hrr]) ht.le,
        mul_le_mul_of_nonneg_right htop he,le_of_not_gt hsmall]
    rw [show 3 * e / t = 6 * (e / (2*t)) by ring] at hl
    linarith only [hc,hl]

/-- Summing the endpoint certificates. The count m is the number of
blocks, u the number of unmatched vertices and j the number of singleton
marks. Both ends of every large or medium link are counted. -/
theorem sum_endpoints {V : Type} (vertices : Finset V)
    (r l a s n j : V → ℕ) (e : V → ℝ)
    {m u P N J h b : ℝ} (ht : 0 < t) (htop : t ≤ 1/4)
    (he : ∀ v ∈ vertices, 0 ≤ e v)
    (hr : ∀ v ∈ vertices, r v = 1 ∨ r v = 2)
    (hinc : ∀ v ∈ vertices, (l v : ℝ) * (1 - t) + a v * t ≤ r v + e v)
    (hN : ∀ v ∈ vertices, r v = 1 → l v + a v + s v = 2 → 0 < l v → s v = 0 → 1 ≤ n v)
    (hj : ∀ v ∈ vertices, j v ≤ 1)
    (hmark : ∀ v ∈ vertices, 0 < j v → r v = 2 ∧ a v = 3 ∧ l v = 0)
    (hv : (vertices.card : ℝ) = 2*m - u)
    (hsr : (∑ v ∈ vertices, (r v : ℝ)) = 2*m)
    (hsl : (∑ v ∈ vertices, (l v : ℝ)) = 2*h)
    (hsa : (∑ v ∈ vertices, (a v : ℝ)) = 2*b)
    (hsd : (∑ v ∈ vertices, ((l v + a v + s v - 2 : ℕ) : ℝ)) = P)
    (hsn : (∑ v ∈ vertices, (n v : ℝ)) = N)
    (hsj : (∑ v ∈ vertices, (j v : ℝ)) = J)
    (hse : (∑ v ∈ vertices, e v) = 2*ξ) :
    h + 2/3 * b ≤ 4/3 * m + (P + N - u - J) / 3 + ξ / t := by
  have hc := sum_le_sum (s := vertices) fun v hv' =>
    endpoint_charge ht htop (he v hv') (hr v hv') (hinc v hv')
      (hN v hv') (hj v hv') (hmark v hv')
  simp only [sum_add_distrib,sum_sub_distrib,div_eq_mul_inv,← sum_mul,
    sum_const,nsmul_eq_mul,mul_one,hv,hsr,hsl,hsa,hsd,hsn,hsj,hse] at hc
  rw [show 2*ξ * (2*t)⁻¹ = ξ / t by ring] at hc
  linarith only [hc]

end MAP.MarkedCuts
