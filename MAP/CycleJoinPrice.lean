/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.CycleJoinCapacity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparing prices of the auxiliary join and the fractional vector

The price is w on matching labels and w + u - z e on external labels.
In the comparison, the increment u - z e is applied only to positive
external labels since parallel capacity was transferred to the matching.
-/

@[expose] public section
noncomputable section
namespace MAP.CycleJoin

open Finset Cslib.Multigraph

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq F] [DecidableEq E] (G : Network V F E) (z : E → ℝ)
    (w u : ℝ)

def price : F ⊕ E → ℝ := Sum.elim (fun _ => w) (fun e => w + u - z e)

omit [Fintype F] [Fintype E] [DecidableEq F] [DecidableEq E] in
theorem price_pos (hz : ∀ e, z e ≤ 2) (hw : 0 < w) (hu : 2 < w + u) (k : F ⊕ E) :
    0 < price z w u k := by
  cases k with
  | inl f => exact hw
  | inr e => exact sub_pos.mpr ((hz e).trans_lt hu)

omit [Fintype F] [Fintype E] [DecidableEq F] [DecidableEq E] in
theorem price_sum (J : Finset (F ⊕ E)) :
    (∑ k ∈ J, price z w u k) =
    w * J.card + u * J.toRight.card - ∑ e ∈ J.toRight, z e := by
  have he := sum_disjSum J.toLeft J.toRight (price z w u)
  rw [toLeft_disjSum_toRight] at he
  rw [he,← card_toLeft_add_card_toRight (u := J)]
  simp only [price,Sum.elim_inl,Sum.elim_inr,sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.cast_add]
  ring

omit [Fintype V] in
theorem price_capacity (hz : ∀ e, 0 ≤ z e) :
    (∑ k, price z w u k * capacity G z k) =
    w * Fintype.card F / 3 + 2 / 3 * w * (∑ e, z e) +
    2 / 3 * (u * (∑ e ∈ external G z, z e) - ∑ e ∈ external G z, z e ^ 2) := by
  have hc (e : E) : price z w u (redirect G e) * (2 / 3 * z e) =
      2 / 3 * w * z e +
      (if e ∈ external G z then 2 / 3 * (u * z e - z e ^ 2) else 0) := by
    unfold redirect
    split
    next h =>
      have hn : e ∉ external G z := by
        obtain ⟨f,hf⟩ := h
        exact fun h => ((mem_external G z).mp h).2 f hf
      rw [ite_eq_right hn,price,Sum.elim_inl]
      ring
    next h =>
      rw [price,Sum.elim_inr]
      rcases (hz e).eq_or_lt with he|he
      · simp [← he]
      rw [ite_eq_left ((mem_external G z).mpr ⟨he,not_exists.mp h⟩)]
      ring
  rw [capacity_sum]
  simp only [hc]
  simp only [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,
    ← mul_sum,sum_sub_distrib,price,Sum.elim_inl,sum_const,nsmul_eq_mul,card_univ]
  ring

/-- Among all supported joins, take a cheapest one. Strictly positive
prices ensure that it has no proper subset that is also a join. -/
theorem minimize (c : F ⊕ E → ℝ) (hc : ∀ i, 0 < c i)
    {J₀ : Finset (F ⊕ E)} (hj : Join.IsJoin (ends G) univ J₀)
    (hs : J₀.toRight ⊆ external G z) :
    ∃ J : Finset (F ⊕ E), Join.IsJoin (ends G) univ J ∧ J.toRight ⊆ external G z ∧
      Minimal G z c J ∧ Thin G J ∧ (∑ k ∈ J, c k) ≤ ∑ k ∈ J₀, c k := by
  classical
  let L := univ.filter (fun K : Finset (F ⊕ E) =>
    Join.IsJoin (ends G) univ K ∧ K.toRight ⊆ external G z)
  have he (K) : K ∈ L ↔ Join.IsJoin (ends G) univ K ∧ K.toRight ⊆ external G z := by
    simp [L]
  have h₀ := (he J₀).mpr ⟨hj,hs⟩
  obtain ⟨J,hJ,hmin⟩ := exists_min_image L (fun K => ∑ k ∈ K, c k) ⟨J₀,h₀⟩
  obtain ⟨hjoin,hsub⟩ := (he J).mp hJ
  have hm : Minimal G z c J := fun K hk hk' => hmin K ((he K).mpr ⟨hk,hk'⟩)
  exact ⟨J,hjoin,hsub,hm,thin_of_minimal G z c hc hsub hm,hmin J₀ h₀⟩

omit [Fintype V] in
theorem compare (hz : ∀ e, 0 ≤ z e) (J : Finset (F ⊕ E))
    (hcard : Fintype.card F ≤ J.card)
    (hc : (∑ k ∈ J, price z w u k) ≤ ∑ k, price z w u k * capacity G z k) :
    w / 2 * ((J.card - Fintype.card F : ℕ) : ℝ) +
    u / 2 * (((Fintype.card F - J.toLeft.card : ℕ) : ℝ) + ((J.card - Fintype.card F : ℕ) : ℝ)) -
    (∑ e ∈ J.toRight, z e) / 2 ≤
    w / 3 * ((∑ e, z e) - Fintype.card F) + u / 3 * (∑ e ∈ external G z, z e) -
    (∑ e ∈ external G z, z e ^ 2) / 3 := by
  have hl := card_le_univ J.toLeft
  have hsum : (J.toLeft.card : ℝ) + J.toRight.card = J.card := by
    exact_mod_cast card_toLeft_add_card_toRight (u := J)
  rw [price_sum,price_capacity G z w u hz] at hc
  rw [Nat.cast_sub hcard,Nat.cast_sub hl]
  linarith only [hc,congrArg (u * ·) hsum]

end MAP.CycleJoin
