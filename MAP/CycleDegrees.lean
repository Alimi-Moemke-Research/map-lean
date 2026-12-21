/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.CyclePieces
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Counting the join labels in a component
-/

@[expose] public section
noncomputable section
namespace MAP.CycleJoin

open Finset Cslib.Multigraph

variable {V F E I : Type} [Fintype V] [Fintype F] [Fintype E] [Fintype I]
    [DecidableEq V] [DecidableEq F] [DecidableEq E] [DecidableEq I]

theorem inside_degrees (p : I → Sym2 V) (hl : ∀ i, ¬(p i).IsDiag)
    (L : Finset I) (D : Finset V) :
    ∑ v ∈ D, (incidence p v ∩ inside p L D).card = 2 * (inside p L D).card := by
  let K := inside p L D
  have he (v : V) : (incidence p v ∩ K).card = ∑ i ∈ K, if v ∈ p i then 1 else 0 := by
    have hh : incidence p v ∩ K = K.filter fun i => v ∈ p i := by
      ext i
      simp only [mem_inter,mem_incidence,hl,not_false_eq_true,true_and,mem_filter,and_comm]
    rw [hh]
    simp
  change (∑ v ∈ D, (incidence p v ∩ K).card) = 2 * K.card
  simp_rw [he]
  rw [sum_comm]
  have hi (i : I) (hi : i ∈ K) : (∑ v ∈ D, if v ∈ p i then 1 else 0) = (2 : ℕ) := by
    have hh : D.filter (fun v => v ∈ p i) = (p i).toFinset := by
      ext v
      rw [mem_filter,Sym2.mem_toFinset]
      exact and_iff_right_of_imp ((mem_inside.mp hi).2 v)
    simpa [hh] using Sym2.card_toFinset_of_not_isDiag _ (hl i)
  rw [sum_congr rfl hi,sum_const,smul_eq_mul,mul_comm]

variable (G : Network V F E) (J : Finset (F ⊕ E)) (D : Finset V)

omit [Fintype E] [DecidableEq F] [DecidableEq E] in
theorem taken_le : (taken G J D).card ≤ (pairs G D).card :=
  card_le_card fun _ h => mem_inside.mpr ⟨mem_univ _,(mem_inside.mp h).2⟩

theorem Piece.degree_sum (h : Piece G J D) (hp : ∀ v, (incidence G.free v).card = 1)
    (hj : Join.IsJoin (ends G) univ J) :
    D.card ≤ 2 * (taken G J D).card + 2 * (paid G J D).card ∧
    (surplus G J D = 0 → ∀ v ∈ D, (incidence G.free v ∩ taken G J D).card +
      (incidence G.paid v ∩ paid G J D).card = 1) := by
  let degree (v : V) := (incidence G.free v ∩ taken G J D).card +
    (incidence G.paid v ∩ paid G J D).card
  have hdeg (v) (hv : v ∈ D) : 1 ≤ degree v := by
    have hh := h.single G J D hj v hv
    unfold degree
    omega
  have he : (∑ v ∈ D, degree v) = 2 * (taken G J D).card + 2 * (paid G J D).card := by
    unfold degree taken paid
    rw [sum_add_distrib,inside_degrees _ G.free_loopless,inside_degrees _ G.paid_loopless]
  have hc : ∑ _v ∈ D, 1 = D.card := by simp
  have hh := sum_le_sum hdeg
  rw [hc,he] at hh
  refine ⟨hh,?_⟩
  intro hd v hv
  have hi := h.count G J D hp
  have ht := taken_le G J D
  unfold surplus omitted at hd
  have heq : ∑ _v ∈ D, 1 = ∑ v ∈ D, degree v := by rw [he,hc]; omega
  exact ((sum_eq_sum_iff_of_le hdeg).mp heq v hv).symm

theorem Piece.exact_degrees (h : Piece G J D) (hp : ∀ v, (incidence G.free v).card = 1)
    (hj : Join.IsJoin (ends G) univ J) (hd : surplus G J D = 0) :
    ∀ v ∈ D, (incidence G.free v ∩ taken G J D).card +
      (incidence G.paid v ∩ paid G J D).card = 1 :=
  (h.degree_sum G J D hp hj).2 hd

theorem Piece.paid_count (h : Piece G J D) (hp : ∀ v, (incidence G.free v).card = 1)
    (hj : Join.IsJoin (ends G) univ J) :
    (paid G J D).card = omitted G J D + surplus G J D := by
  have hh := (h.degree_sum G J D hp hj).1
  have he := h.count G J D hp
  unfold surplus omitted
  omega

end MAP.CycleJoin
