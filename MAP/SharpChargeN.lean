/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.SharpCharge
import MAP.ForestPaths
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# The exceptional endpoints in Appendix D

The threshold average uses the number N of irregular vertices with
paid degree at most two. Under feasibility this is precisely the number
of matched vertices of paid degree two with a large incidence and a
second medium or large incidence.
-/

@[expose] public section
noncomputable section
namespace MAP.Sparse

open Finset Cslib.Multigraph Cslib.WeightedCut

variable {V F E : Type} [Fintype F] [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E]
    (G : Network V F E) (x : E → ℝ) (t : ℝ)

/-- The explicit description used in the sharpened count. -/
def exceptional : Finset V :=
  univ.filter (fun v => (incidence G.free v).card = 1 ∧ degree G x v = 2 ∧
    0 < count G (large x t) v ∧ count G (large x t) v + count G (medium x t) v = 2)

theorem low_irregular_eq_exceptional (hi : G.IsInstance) (hx : G.LPFeasible x)
    (ht : 0 < t) (ht' : t ≤ 1 / 4) :
    (irregular G x t).filter (fun v => degree G x v ≤ 2) = exceptional G x t := by
  ext v
  simp only [exceptional,mem_filter,mem_irregular,mem_univ,true_and]
  constructor
  · rintro ⟨hir,hd⟩
    let B := (incidence G.paid v).filter (fun e => 0 < x e)
    have hdeg : degree G x v = B.card := rfl
    have hc := hx.2 {v} (isNonTrivialCut_singleton hi.1 v)
    have hb : ∑ e ∈ B, x e = ∑ e ∈ incidence G.paid v, x e := by
      exact sum_filter_of_ne fun e _ h => lt_of_le_of_ne (hx.1 e).1 (Ne.symm h)
    rw [Forest.singleton_cut _ G.free_loopless,Forest.singleton_cut _ G.paid_loopless,
      ← hb] at hc
    have hl : count G (large x t) v =
        ∑ e ∈ B, if 1 - t ≤ x e then 1 else 0 := by
      rw [count,sum_boole]
      congr 1
      ext e
      simp only [B,large,mem_inter,mem_filter,mem_univ,true_and]
      exact ⟨fun h => ⟨⟨h.1,by linarith [h.2]⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
    have hm : count G (medium x t) v =
        ∑ e ∈ B, if t ≤ x e ∧ x e < 1 - t then 1 else 0 := by
      rw [count,sum_boole]
      congr 1
      ext e
      simp only [B,medium,mem_inter,mem_filter,mem_univ,true_and]
      exact ⟨fun h => ⟨⟨h.1,ht.trans_le h.2.1⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
    have hf := hi.2.1 v
    have hpair : B.card = 2 := by
      by_contra hn
      have hcap := G.support_feasible hx {v} (isNonTrivialCut_singleton hi.1 v)
      have heq : incidence G.paid v ∩ (univ.filter (fun e => 0 < x e)) = B := by
        ext e
        simp [B]
      rw [Forest.singleton_cut _ G.free_loopless,Forest.singleton_cut _ G.paid_loopless,
        heq] at hcap
      have hmatched : (incidence G.free v).card = 1 := by omega
      obtain ⟨e,he⟩ := card_eq_one.mp (show B.card = 1 by omega)
      rw [he,sum_singleton,hmatched,Nat.cast_one] at hc
      have he' : 1 - t ≤ x e := by linarith
      apply hir
      refine ⟨hd,.inl ⟨hmatched,.inr ⟨?_,?_⟩⟩⟩
      · rw [hm,he,sum_singleton,ite_eq_right (fun h => not_lt.mpr he' h.2)]
      · rw [hl,he,sum_singleton,ite_eq_left he']
    obtain ⟨e,f,hne,hef,hord⟩ : ∃ e f, e ≠ f ∧ B = {e,f} ∧ x e ≤ x f := by
      obtain ⟨e,f,hne,hef⟩ := card_eq_two.mp hpair
      rcases le_total (x e) (x f) with h|h
      · exact ⟨e,f,hne,hef,h⟩
      · exact ⟨f,e,hne.symm,hef.trans (pair_comm e f),h⟩
    rw [hef,sum_pair hne] at hc hl hm
    by_cases hfree : (incidence G.free v).card = 0
    · rw [hfree,Nat.cast_zero] at hc
      have he : 1 - t ≤ x e := by linarith [(hx.1 f).2]
      have hff := he.trans hord
      apply False.elim
      apply hir
      refine ⟨hd,.inr ⟨hfree,?_,?_⟩⟩
      · simp [hm,not_lt.mpr he,not_lt.mpr hff]
      · simp [hl,he,hff]
    have hmatched : (incidence G.free v).card = 1 := by omega
    rw [hmatched,Nat.cast_one] at hc
    have hff : 1 - t ≤ x f := by
      by_contra! h
      have he : t ≤ x e := by linarith
      have he' := hord.trans_lt h
      apply hir
      refine ⟨hd,.inl ⟨hmatched,.inl ⟨?_,?_⟩⟩⟩
      · simp [hm,he,he',he.trans hord,h]
      · simp [hl,not_le.mpr he',not_le.mpr h]
    have he : t ≤ x e := by
      by_contra! h
      have he' : x e < 1 - t := by linarith
      apply hir
      refine ⟨hd,.inl ⟨hmatched,.inr ⟨?_,?_⟩⟩⟩
      · simp [hm,not_le.mpr h,not_lt.mpr hff]
      · simp [hl,not_le.mpr he',hff]
    refine ⟨hmatched,hdeg.trans hpair,?_⟩
    rcases lt_or_ge (x e) (1 - t) with h|h
    · simp [hm,hl,he,h,not_le.mpr h,hff,not_lt.mpr hff]
    · simp [hm,hl,h,not_lt.mpr h,hff,not_lt.mpr hff]
  · rintro ⟨hf,hd,hl,hm⟩
    refine ⟨?_,hd.le⟩
    rintro ⟨_,h⟩
    omega

theorem N_eq_exceptional_card (hi : G.IsInstance) (hx : G.LPFeasible x)
    (ht : 0 < t) (ht' : t ≤ 1 / 4) :
    N G x t = (exceptional G x t).card := by
  rw [N,low_irregular_eq_exceptional G x t hi hx ht ht']

end MAP.Sparse
