/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.WeightedMatroidStep
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Distributions respecting supermodular lower bounds and disjoint pairs

The common feasible region of the rank inequalities, pair covers and
unit boxes is integral. At a fractional point, perturb in both directions
and express the point as a convex combination of the two new points.
Each component has strictly fewer slack inequalities.
-/

@[expose] public section
namespace MAP.Weighted
open Finset
variable {E : Type} [Fintype E] [DecidableEq E] (r : Finset E → ℕ) (K : Finset (Finset E))

namespace Rows

def Represent (x : E → ℝ) : Prop :=
  ∃ (I : Type) (s : Finset I) (μ : I → ℝ) (T : I → Finset E),
    (∀ i ∈ s, 0 < μ i) ∧ (∑ i ∈ s, μ i) = 1 ∧
    (∀ e, (∑ i ∈ s, if e ∈ T i then μ i else 0) = x e) ∧
    (∀ i ∈ s, ∀ A, r A ≤ (A ∩ T i).card) ∧
    (∀ i ∈ s, ∀ A ∈ K, (A ∩ T i).Nonempty)

omit [Fintype E] in
private theorem mix (x y z : E → ℝ) (u v : ℝ) (hu : 0 < u) (hv : 0 < v)
    (huv : u + v = 1) (heq : ∀ e, u * y e + v * z e = x e)
    (hy : Represent r K y) (hz : Represent r K z) : Represent r K x := by
  obtain ⟨I,s,μ,L,hμ,hs,hm,hl,hl'⟩ := hy
  obtain ⟨J,t,ν,R,hν,ht,hn,hr,hr'⟩ := hz
  refine ⟨I ⊕ J,s.disjSum t,Sum.elim (fun i => u * μ i) (fun j => v * ν j),Sum.elim L R,
    ?_,?_,?_,?_,?_⟩
  · rintro (i|j) hi
    · exact mul_pos hu (hμ i (inl_mem_disjSum.mp hi))
    · exact mul_pos hv (hν j (inr_mem_disjSum.mp hi))
  · rw [sum_disjSum]
    simp only [Sum.elim_inl,Sum.elim_inr,← mul_sum,hs,ht,mul_one,huv]
  · intro e
    rw [sum_disjSum]
    rw [← heq,← hm,← hn,mul_sum,mul_sum]
    simp only [Sum.elim_inl,Sum.elim_inr,mul_ite_zero]
    rfl
  · rintro (i|j) hi
    · exact hl i (inl_mem_disjSum.mp hi)
    · exact hr j (inr_mem_disjSum.mp hi)
  · rintro (i|j) hi
    · exact hl' i (inl_mem_disjSum.mp hi)
    · exact hr' j (inr_mem_disjSum.mp hi)

private theorem pure (x : E → ℝ) (hx : Valid r K x)
    (hn : ¬ (fractional x).Nonempty) : Represent r K x := by
  obtain ⟨hbox,hlo,hcover⟩ := (valid_iff r K x).mp hx
  let T := univ.filter (fun e => x e = 1)
  have he (e) : x e = if e ∈ T then 1 else 0 := by
    by_cases h : x e = 1
    · simp [T,h]
    have hz : x e = 0 := (hbox e).1.eq_or_lt.elim Eq.symm fun hp =>
      (hn ⟨e,frac_iff.mpr ⟨hp,(hbox e).2.lt_of_ne h⟩⟩).elim
    simp [T,hz]
  have hc (A : Finset E) : ∑ e ∈ A, x e = ((A ∩ T).card : ℝ) := by
    rw [sum_congr rfl (fun e (_ : e ∈ A) => he e),sum_boole,filter_mem_eq_inter]
  refine ⟨Unit,{()},fun _ => 1,fun _ => T,by simp,by simp,?_,?_,?_⟩
  · intro e
    rw [sum_singleton]
    exact (he e).symm
  · intro _ _ A
    have := hlo A
    rw [hc] at this
    exact_mod_cast this
  · intro _ _ A ha
    have := hcover A ha
    rw [hc] at this
    exact card_pos.mp (show 1 ≤ (A ∩ T).card by exact_mod_cast this)

theorem decompose (hs : ∀ A B, r A + r B ≤ r (A ∩ B) + r (A ∪ B))
    (hr : ∀ A, 2 * r A ≤ A.card) (hd : Separate K) (x : E → ℝ)
    (hx : Valid r K x) : Represent r K x := by
  by_cases hn : (fractional x).Nonempty
  · obtain ⟨d,hne,hzero⟩ := tangent r K hs hr hd x hx hn
    obtain ⟨a,ha,hy,hy'⟩ := step r K x d hx hne hzero
    obtain ⟨b,hb,hz,hz'⟩ := step r K x (-d) hx (neg_ne_zero.mpr hne) (by
      intro i hi
      rw [value_neg,hzero i hi,neg_zero])
    have hab := add_pos ha hb
    refine mix r K x (move x d a) (move x (-d) b) (b / (a + b)) (a / (a + b))
      (div_pos hb hab) (div_pos ha hab) ?_ ?_ (decompose hs hr hd _ hy) (decompose hs hr hd _ hz)
    · rw [← add_div,add_comm b a,div_self hab.ne']
    · intro e
      rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_eq_iff hab.ne']
      simp only [move,Pi.neg_apply]
      ring
  exact pure r K x hx hn
termination_by (slack r K x).card
decreasing_by all_goals assumption

end Rows

/-- Decompose the half vector into incidence vectors satisfying the rank
lower bounds and meeting each pair in the disjoint family. -/
theorem pair_decomposition
    (hs : ∀ A B, r A + r B ≤ r (A ∩ B) + r (A ∪ B))
    (hr : ∀ A, 2 * r A ≤ A.card)
    (hk : ∀ A ∈ K, A.card = 2)
    (hd : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → Disjoint A B) :
    ∃ (I : Type) (s : Finset I) (μ : I → ℝ) (T : I → Finset E),
      (∀ i ∈ s, 0 < μ i) ∧ (∑ i ∈ s, μ i) = 1 ∧
      (∀ e, (∑ i ∈ s, if e ∈ T i then μ i else 0) = 1 / 2) ∧
      (∀ i ∈ s, ∀ A, r A ≤ (A ∩ T i).card) ∧
      (∀ i ∈ s, ∀ A ∈ K, (A ∩ T i).Nonempty) := by
  apply Rows.decompose r K hs hr hd (fun _ => 1/2)
  rw [Rows.valid_iff]
  refine ⟨fun _ => by norm_num,?_,?_⟩
  · intro A
    have h : 2 * (r A : ℝ) ≤ A.card := by exact_mod_cast hr A
    rw [sum_const,nsmul_eq_mul]
    linarith
  · intro A ha
    rw [sum_const,nsmul_eq_mul,hk A ha]
    norm_num

end MAP.Weighted
