/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Residual
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rounding multiple residual copies

Fixed labels have capacity a and medium labels have unit capacity.
Give each remaining eligible label d optional copies. Buying even one
copy makes the label available at capacity d, so projecting purchases
to the original labels preserves the demand and cannot increase cost.
-/

@[expose] public section
namespace MAP.Sparse

open Finset Cslib.Multigraph Cslib.WeightedCut

variable {V F E : Type} (G : Network V F E) (d : ℕ)

private def layers : Network V (F ⊕ E) (E × Fin d) where
  free := Half.ends G
  paid i := G.paid i.1
  free_loopless := by
    rintro (f | e)
    · exact G.free_loopless f
    · exact G.paid_loopless e
  paid_loopless i := G.paid_loopless i.1

variable [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq F] [DecidableEq E]

omit [Fintype F] [DecidableEq F] [DecidableEq E] in
private theorem layers_cut (S : Finset V) :
    edgeCut (layers G d).paid S = edgeCut G.paid S ×ˢ (univ : Finset (Fin d)) := by
  ext i
  simp only [mem_product,mem_univ,and_true,mem_edgeCut,layers]

variable (a : ℕ) (T M U : Finset E)

private def base (a : ℕ) (T M : Finset E) : F ⊕ E → ℕ :=
  Sum.elim (fun _ => a) (fun e => (if e ∈ T then a else 0) + (if e ∈ M then 1 else 0))

omit [DecidableEq F] in
private theorem base_sum (S : Finset V) :
    ∑ i ∈ edgeCut (Half.ends G) S, base a T M i =
      a * ((edgeCut G.free S).card + (edgeCut G.paid S ∩ T).card) +
        (edgeCut G.paid S ∩ M).card := by
  rw [Half.cut_ends,sum_disjSum]
  simp only [base,Sum.elim_inl,Sum.elim_inr,sum_add_distrib,sum_const,smul_eq_mul,
    sum_boole,Nat.cast_id,filter_mem_eq_inter]
  rw [sum_ite_mem _ T (fun _ => a),sum_const,smul_eq_mul]
  ring

omit [Fintype F] [DecidableEq F] in
private theorem layers_sum (y : E → ℝ) (S : Finset V) :
    (∑ i ∈ edgeCut (layers G d).paid S, if i.1 ∈ U then y i.1 else 0) =
      d * ∑ e ∈ edgeCut G.paid S ∩ U, y e := by
  rw [layers_cut,sum_product]
  trans ∑ e ∈ edgeCut G.paid S, d * (if e ∈ U then y e else 0)
  · refine sum_congr rfl fun e _ => ?_
    simp [nsmul_eq_mul]
  rw [← mul_sum,sum_ite_mem]

omit [Fintype V] [Fintype F] [DecidableEq F] [DecidableEq V] in
private theorem layers_cost (y : E → ℝ) :
    (∑ i : E × Fin d, if i.1 ∈ U then y i.1 else 0) =
      d * ∑ e ∈ U, y e := by
  rw [Fintype.sum_prod_type]
  trans ∑ e, d * (if e ∈ U then y e else 0)
  · refine sum_congr rfl fun e _ => ?_
    simp [nsmul_eq_mul]
  rw [← mul_sum,sum_ite_mem,univ_inter]

omit [Fintype F] [DecidableEq F] in
private theorem layers_count (S : Finset V) (Q : Finset (E × Fin d)) :
    (edgeCut (layers G d).paid S ∩ Q).card ≤
      d * (edgeCut G.paid S ∩ Q.image Prod.fst).card := by
  rw [layers_cut]
  refine le_trans (b := ((edgeCut G.paid S ∩ Q.image Prod.fst) ×ˢ
    (univ : Finset (Fin d))).card) (card_le_card ?_) ?_
  · intro i hi
    obtain ⟨hl,hq⟩ := mem_inter.mp hi
    exact mem_product.mpr ⟨mem_inter.mpr ⟨(mem_product.mp hl).1,mem_image_of_mem _ hq⟩,mem_univ _⟩
  · rw [card_product,card_univ,Fintype.card_fin,Nat.mul_comm]

/-- A common residual construction for both demands in Appendix D. -/
theorem supplement {k : ℕ} (hj : Residual.Jain k) (y : E → ℝ)
    (hy : ∀ e ∈ U, 0 ≤ y e ∧ y e ≤ 1)
    (hs : ∀ S, IsNonTrivialCut S →
      (k : ℝ) ≤ (↑(a * ((edgeCut G.free S).card + (edgeCut G.paid S ∩ T).card) +
        (edgeCut G.paid S ∩ M).card) : ℝ) + d * ∑ e ∈ edgeCut G.paid S ∩ U, y e) :
    ∃ P ⊆ U, (P.card : ℝ) ≤ 2 * d * ∑ e ∈ U, y e ∧
      ∀ S, IsNonTrivialCut S →
      k ≤ a * ((edgeCut G.free S).card + (edgeCut G.paid S ∩ T).card) +
        (edgeCut G.paid S ∩ M).card + d * (edgeCut G.paid S ∩ P).card := by
  let z (i : E × Fin d) := if i.1 ∈ U then y i.1 else 0
  have hz (i : E × Fin d) : 0 ≤ z i ∧ z i ≤ 1 := by
    unfold z
    split
    next hi => exact hy _ hi
    exact ⟨le_rfl,zero_le_one⟩
  have hcut (S : Finset V) (hS : IsNonTrivialCut S) :
      (k : ℝ) ≤ (∑ i ∈ edgeCut (layers G d).free S, (base a T M i : ℝ)) +
        (∑ _i ∈ edgeCut (layers G d).paid S, (↑(0 : ℕ) : ℝ)) +
        ∑ i ∈ edgeCut (layers G d).paid S, z i := by
    have hh := hs S hS
    rw [← base_sum G a T M,Nat.cast_sum,← layers_sum G d U] at hh
    simp only [Nat.cast_zero,sum_const_zero,add_zero]
    exact hh
  obtain ⟨Q,hq,hc,hk⟩ :=
    hj.reserve (layers G d) (base a T M) (fun _ => 0) z (fun _ => 1)
      hz hcut (fun _ => zero_lt_one)
  refine ⟨Q.image Prod.fst,?_,?_,?_⟩
  · intro e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    by_contra hn
    have hh := hq i hi
    simp [z,hn] at hh
  · simp only [sum_const,nsmul_eq_mul,mul_one,one_mul,z,layers_cost] at hc
    rw [mul_assoc]
    exact le_trans (by exact_mod_cast card_image_le) hc
  intro S hS
  have hh := hk S hS
  simp only [sum_const_zero,add_zero] at hh
  change k ≤ (∑ i ∈ edgeCut (Half.ends G) S, base a T M i) +
    (edgeCut (layers G d).paid S ∩ Q).card at hh
  rw [base_sum] at hh
  exact hh.trans (Nat.add_le_add_left (layers_count G d S Q) _)

end MAP.Sparse
