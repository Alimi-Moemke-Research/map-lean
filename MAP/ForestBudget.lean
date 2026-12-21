/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.ForestReduction
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # Charging branching and internal endpoints to the singleton excess -/

@[expose] public section
namespace MAP.Forest

open Finset Cslib.Multigraph

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E] [DecidableEq V]
    {G : Network V F E} {x : E → ℝ}

def internalEnds (G : Network V F E) (e : E) : Finset V :=
  (univ \ terminals G).filter fun v => v ∈ G.paid e

omit [Fintype E] in
theorem thinEnds_subset (G : Network V F E) (e : E) :
    thinEnds G e ⊆ internalEnds G e := by
  intro v hv
  obtain ⟨_,hd,he⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,fun h => by
    have := mem_terminals.mp h
    omega⟩,he⟩

omit [Fintype E] in
theorem internalEnds_empty {e : E} (he : ∀ v ∈ G.paid e, v ∈ terminals G) :
    internalEnds G e = ∅ := by
  apply eq_empty_of_forall_notMem
  intro v hv
  obtain ⟨h,hv'⟩ := mem_filter.mp hv
  exact (mem_sdiff.mp h).2 (he v hv')

theorem internalMass_eq (G : Network V F E) (x : E → ℝ) :
    internalMass G x = ∑ e, ((internalEnds G e).card : ℝ) * x e := by
  classical
  have he (v : V) : (∑ e ∈ edgeCut G.paid {v}, x e) =
      ∑ e, if v ∈ G.paid e then x e else 0 := by
    rw [singleton_cut G.paid G.paid_loopless,← sum_filter]
    simp [incidence,G.paid_loopless]
  unfold internalMass
  simp_rw [he]
  rw [sum_comm]
  exact sum_congr rfl fun e _ => by rw [← sum_filter,sum_const,nsmul_eq_mul]; rfl

theorem IsForest.budget (h : IsForest G) (n : 2 ≤ Fintype.card V)
    (hx : G.LPFeasible x) :
    (branching G : ℝ) + internalMass G x ≤
      2 * ((∑ e, x e) - (parts G).card) := by
  have he : (branching G : ℝ) + internalMass G x =
      ∑ v ∈ univ \ terminals G, G.excess x v := by
    have hb : branching G = ∑ v ∈ univ \ terminals G, (degree G v - 2) := by
      apply Eq.symm
      refine sum_subset (subset_univ _) ?_
      intro v hv hn
      have hv' : v ∈ terminals G := by
        by_contra ht
        exact hn (mem_sdiff.mpr ⟨hv,ht⟩)
      exact Nat.sub_eq_zero_of_le ((mem_terminals.mp hv').trans (by decide))
    rw [hb,Nat.cast_sum,internalMass,← sum_add_distrib]
    refine sum_congr rfl fun v hv => ?_
    have hdeg : 2 ≤ degree G v := by
      have := mt mem_terminals.mpr (mem_sdiff.mp hv).2
      omega
    rw [Nat.cast_sub hdeg,Network.excess,singleton_cut _ G.free_loopless]
    unfold degree
    rw [Nat.cast_ofNat,sub_add_eq_add_sub]
  rw [he]
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun v _ _ => G.excess_nonneg n hx.2 v)).trans_eq ?_
  rw [G.sum_excess]
  have hc : (Fintype.card F : ℝ) + (parts G).card = Fintype.card V := by
    exact_mod_cast h.count
  linarith only [hc]

variable [DecidableEq E]

theorem internalLinks_le (hx : ∀ e, 0 ≤ x e) :
    (∑ e ∈ internalLinks G, x e) ≤ internalMass G x := by
  rw [internalMass_eq]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (internalLinks G))
    (fun e _ _ => mul_nonneg (Nat.cast_nonneg _) (hx e)))
  apply sum_le_sum
  intro e he
  have hpos : (internalEnds G e).Nonempty := by
    have h := (mem_sdiff.mp he).2
    rw [terminalLinks,mem_filter] at h
    push Not at h
    obtain ⟨v,hv,hv'⟩ := h (mem_univ _)
    exact ⟨v,mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hv'⟩,hv⟩⟩
  exact le_mul_of_one_le_left (hx e) (Nat.one_le_cast.mpr (card_pos.mpr hpos))

theorem endpoint_budget (hx : ∀ e, 0 ≤ x e) :
    ∑ e ∈ internalLinks G, ((thinEnds G e).card : ℝ) * x e ≤ internalMass G x := by
  rw [internalMass_eq]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (internalLinks G))
    (fun e _ _ => mul_nonneg (Nat.cast_nonneg _) (hx e)))
  exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card (thinEnds_subset G e))) (hx e)

end MAP.Forest
