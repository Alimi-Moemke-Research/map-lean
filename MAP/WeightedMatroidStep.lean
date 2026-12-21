/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.WeightedMatroidKernel
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Perturbing the rank and pair constraints

A fractional feasible point admits a nonzero direction preserving every
tight inequality. Moving along this direction to the first newly tight
inequality strictly decreases the number of slack inequalities.
-/

@[expose] public section
namespace MAP.Weighted.Rows
open Finset
variable {E : Type} [Fintype E] [DecidableEq E] (r : Finset E → ℕ) (K : Finset (Finset E))

abbrev Row := E ⊕ E ⊕ Finset E ⊕ ↥K

noncomputable def value (x : E → ℝ) : Row K → ℝ
  | .inl e => x e
  | .inr (.inl e) => -(x e)
  | .inr (.inr (.inl A)) => ∑ e ∈ A, x e
  | .inr (.inr (.inr A)) => ∑ e ∈ A.val, x e

noncomputable def rhs : Row K → ℝ
  | .inl _ => 0
  | .inr (.inl _) => -1
  | .inr (.inr (.inl A)) => r A
  | .inr (.inr (.inr _)) => 1

def Valid (x : E → ℝ) : Prop := ∀ i, rhs r K i ≤ value K x i

omit [Fintype E] [DecidableEq E] in
theorem valid_iff (x : E → ℝ) : Valid r K x ↔
    (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ (∀ A, (r A : ℝ) ≤ ∑ e ∈ A, x e) ∧
    (∀ A ∈ K, (1 : ℝ) ≤ ∑ e ∈ A, x e) := by
  constructor
  · intro h
    refine ⟨fun i => ⟨h (.inl i), ?_⟩,fun A => h (.inr (.inr (.inl A))),
      fun A ha => h (.inr (.inr (.inr ⟨A,ha⟩)))⟩
    exact neg_le_neg_iff.mp (show -(1 : ℝ) ≤ -x i from h (.inr (.inl i)))
  · rintro ⟨hx,hr,hk⟩ (e|e|A|A)
    · exact (hx e).1
    · exact neg_le_neg (hx e).2
    · exact hr A
    · exact hk A.val A.property

noncomputable def slack (x : E → ℝ) := univ.filter (fun i => rhs r K i < value K x i)

theorem tangent (hs : ∀ A B, r A + r B ≤ r (A ∩ B) + r (A ∪ B))
    (hr : ∀ A, 2 * r A ≤ A.card) (hd : Separate K) (x : E → ℝ)
    (hx : Valid r K x) (hn : (fractional x).Nonempty) :
    ∃ d : E → ℝ, d ≠ 0 ∧ ∀ i, rhs r K i = value K x i → value K d i = 0 := by
  obtain ⟨hbox,hlo,_⟩ := (valid_iff r K x).mp hx
  let T := (univ : Finset (Finset E)).filter fun A => (r A : ℝ) = ∑ e ∈ A, x e
  have ht (A) : A ∈ T ↔ (r A : ℝ) = ∑ e ∈ A, x e := by simp [T]
  have hem : ∅ ∈ T := by
    have := hr ∅
    rw [card_empty] at this
    simp [ht,show r ∅ = 0 by omega]
  have hc : ∀ A ∈ T, ∀ B ∈ T, A ∩ B ∈ T ∧ A ∪ B ∈ T := by
    intro A ha B hb
    have h : (r A : ℝ) + r B ≤ r (A ∩ B) + (r (A ∪ B) : ℝ) := by exact_mod_cast hs A B
    rw [(ht A).mp ha,(ht B).mp hb,← sum_union_inter] at h
    rw [ht,ht]
    constructor <;> linarith only [h,hlo (A ∩ B),hlo (A ∪ B)]
  obtain ⟨B,hb,hmax⟩ := exists_max_image T card ⟨∅,hem⟩
  have hsub (A) (ha : A ∈ T) : A ⊆ B := by
    have eq := eq_of_subset_of_card_le subset_union_left (hmax _ (hc _ hb _ ha).2)
    rw [eq]
    exact subset_union_right
  have hi (A) (ha : A ∈ T) : IntegralMass x A :=
    ⟨(r A : ℤ),by rw [Int.cast_natCast]; exact ((ht A).mp ha).symm⟩
  obtain ⟨U,hu,_,hui,hann⟩ := compress x T B hem hb hsub hc hi
  let V := K.filter fun A => (1 : ℝ) = ∑ e ∈ A, x e
  have hv : Separate V :=
    fun a h b k => hd a (mem_filter.mp h).1 b (mem_filter.mp k).1
  have hvi (A) (ha : A ∈ V) : IntegralMass x A :=
    ⟨1,by rw [Int.cast_one]; exact (mem_filter.mp ha).2.symm⟩
  obtain ⟨d,hne,hdu,hdv,hz⟩ := direction x hbox hn U V hu hv hui hvi
  refine ⟨d,hne,?_⟩
  rintro (e|e|A|A) hh <;> simp only [rhs,value] at hh ⊢
  · exact hz e (mem_compl.mpr fun h => (frac_iff.mp h).1.ne hh)
  · rw [hz e (mem_compl.mpr fun h => (frac_iff.mp h).2.ne (neg_inj.mp hh).symm),neg_zero]
  · exact hann d hdu A ((ht A).mpr hh)
  · exact hdv A.val (mem_filter.mpr ⟨A.property,hh⟩)

noncomputable def move (x d : E → ℝ) (t : ℝ) : E → ℝ := fun e => x e + t * d e

omit [Fintype E] [DecidableEq E] in
theorem value_move (x d : E → ℝ) (t : ℝ) (i : Row K) :
    value K (move x d t) i = value K x i + t * value K d i := by
  rcases i with e|e|A|A <;> simp [value,move,sum_add_distrib,mul_sum]
  ring

omit [Fintype E] [DecidableEq E] in
theorem value_neg (d : E → ℝ) (i : Row K) : value K (-d) i = -value K d i := by
  rcases i with e|e|A|A <;> simp [value,sum_neg_distrib]

omit [DecidableEq E] in
theorem step (x d : E → ℝ) (hx : Valid r K x) (hn : d ≠ 0)
    (hzero : ∀ i, rhs r K i = value K x i → value K d i = 0) :
    ∃ t : ℝ, 0 < t ∧ Valid r K (move x d t) ∧
      (slack r K (move x d t)).card < (slack r K x).card := by
  let N := (univ : Finset (Row K)).filter fun i => value K d i < 0
  have hN (i) : i ∈ N ↔ value K d i < 0 := by simp [N]
  have hnon : N.Nonempty := by
    by_contra hb
    apply hn
    funext e
    have h (i) : 0 ≤ value K d i := le_of_not_gt fun hh => hb ⟨i,(hN i).mpr hh⟩
    have hl : 0 ≤ d e := h (.inl e)
    have hu : 0 ≤ -d e := h (.inr (.inl e))
    change d e = 0
    linarith
  let ratio i := (value K x i - rhs r K i) / (-value K d i)
  obtain ⟨j,hj,hmin⟩ := exists_min_image N ratio hnon
  have hneg := (hN j).mp hj
  have hlt : rhs r K j < value K x j := (hx j).lt_of_ne (fun h => hneg.ne (hzero j h))
  have ht : 0 < ratio j := div_pos (sub_pos.mpr hlt) (neg_pos.mpr hneg)
  have heq : ratio j * (-value K d j) = value K x j - rhs r K j :=
    div_mul_cancel₀ _ (neg_ne_zero.mpr hneg.ne)
  refine ⟨ratio j,ht,?_,?_⟩
  · intro i
    rw [value_move]
    by_cases hi : value K d i < 0
    · have h := (le_div_iff₀ (neg_pos.mpr hi)).mp (hmin i ((hN i).mpr hi))
      linarith
    · exact (hx i).trans (le_add_of_nonneg_right (mul_nonneg ht.le (le_of_not_gt hi)))
  · apply card_lt_card
    refine ⟨?_,?_⟩
    · intro i hi
      refine mem_filter.mpr ⟨mem_univ _,(hx i).lt_of_ne ?_⟩
      intro he
      have hh := (mem_filter.mp hi).2
      rw [value_move,hzero i he,mul_zero,add_zero] at hh
      exact hh.ne he
    · intro h
      have hh := (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ j,hlt⟩))).2
      rw [value_move] at hh
      linarith

end MAP.Weighted.Rows
