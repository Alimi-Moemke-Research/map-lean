/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.SparseCore
import MAP.ForestPaths
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Thresholds at which a low-degree vertex is irregular

At a matched vertex with two positive incident values y ≤ z, the
singleton cut gives y + z ≥ 1. Irregularity requires the threshold
to lie in [1 − z, y], whose length is the singleton excess.
-/

@[expose] public section
noncomputable section
namespace MAP.Sparse

open Finset Cslib.Multigraph Cslib.WeightedCut

variable {V F E : Type} [Fintype F] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Network V F E} {x : E → ℝ} {v : V}

private def positive (G : Network V F E) (x : E → ℝ) (v : V) :=
  (incidence G.paid v).filter fun e => 0 < x e

omit [Fintype F] in
private theorem medium_count {t : ℝ} (ht : 0 < t) :
    count G (medium x t) v =
      ∑ e ∈ positive G x v, if t ≤ x e ∧ x e < 1 - t then 1 else 0 := by
  rw [count,sum_boole]
  congr 1
  ext e
  simp only [mem_inter,medium,positive,mem_filter,mem_univ,true_and]
  grind

omit [Fintype F] in
private theorem large_count {t : ℝ} (ht : t ≤ 1 / 4) :
    count G (large x t) v = ∑ e ∈ positive G x v, if 1 - t ≤ x e then 1 else 0 := by
  rw [count,sum_boole]
  congr 1
  ext e
  simp only [mem_inter,large,positive,mem_filter,mem_univ,true_and]
  constructor
  · exact fun h => ⟨⟨h.1,by linarith [h.2]⟩,h.2⟩
  exact fun h => ⟨h.1.1,h.2⟩

variable [Fintype V]

omit [DecidableEq E] in
private theorem excess_positive (hx : G.LPFeasible x) (v : V) :
    G.excess x v = ((incidence G.free v).card : ℝ) + (∑ e ∈ positive G x v, x e) - 2 := by
  have he : ∑ e ∈ positive G x v, x e = ∑ e ∈ incidence G.paid v, x e := by
    refine sum_subset (filter_subset _ _) ?_
    intro e he hn
    exact le_antisymm (le_of_not_gt fun h => hn (mem_filter.mpr ⟨he,h⟩)) (hx.1 e).1
  rw [Network.excess,Forest.singleton_cut _ G.free_loopless,
    Forest.singleton_cut _ G.paid_loopless,he]

private theorem pair_window (hi : G.IsInstance) (hx : G.LPFeasible x)
    (hd : degree G x v ≤ 2) {e f : E} (hne : e ≠ f)
    (hp : positive G x v = {e,f}) (hle : x e ≤ x f) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ t : ℝ, 0 < t → t ≤ 1 / 4 → v ∈ irregular G x t →
      a ≤ t ∧ t ≤ a + G.excess x v := by
  have hs := excess_positive hx v
  rw [hp,sum_pair hne] at hs
  have hnn := G.excess_nonneg hi.1 hx.2 v
  have hu := (hx.1 f).2
  refine ⟨1 - x f,sub_nonneg.mpr hu,?_⟩
  intro t ht hb hir
  have hn := (mem_irregular G x t).mp hir
  have hm := medium_count (G := G) (x := x) (v := v) ht
  have hl := large_count (G := G) (x := x) (v := v) hb
  rw [hp,sum_pair hne] at hm hl
  have hfree := hi.2.1 v
  by_cases hf : (incidence G.free v).card = 0
  · rw [hf,Nat.cast_zero] at hs
    have he : 1 - t ≤ x e := by linarith
    have hf' : 1 - t ≤ x f := he.trans hle
    apply False.elim
    apply hn
    refine ⟨hd,.inr ⟨hf,?_,?_⟩⟩
    · simp [hm,not_lt.mpr he,not_lt.mpr hf']
    simp [hl,he,hf']
  have hf' : (incidence G.free v).card = 1 := by omega
  rw [hf',Nat.cast_one] at hs
  constructor
  · by_contra! h
    have he : t ≤ x e := by linarith
    have he' : x e < 1 - t := by linarith
    have hft : x f < 1 - t := by linarith
    apply hn
    refine ⟨hd,.inl ⟨hf',.inl ⟨?_,?_⟩⟩⟩
    · simp [hm,he,he',he.trans hle,hft]
    simp [hl,not_le.mpr he',not_le.mpr hft]
  · by_contra! h
    have he : x e < t := by linarith
    have he' : x e < 1 - t := by linarith
    have hft : 1 - t ≤ x f := by linarith
    apply hn
    refine ⟨hd,.inl ⟨hf',.inr ⟨?_,?_⟩⟩⟩
    · simp [hm,not_le.mpr he,not_lt.mpr hft]
    simp [hl,not_le.mpr he',hft]


/-- The window may be chosen before the averaging threshold. Vertices
with just one positive incident value are regular at every threshold. -/
theorem irregular_window (hi : G.IsInstance) (hx : G.LPFeasible x) (v : V)
    (hd : degree G x v ≤ 2) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ t : ℝ, 0 < t → t ≤ 1 / 4 → v ∈ irregular G x t →
      a ≤ t ∧ t ≤ a + G.excess x v := by
  by_cases hp : (positive G x v).card = 2
  · obtain ⟨e,f,hne,hef⟩ := card_eq_two.mp hp
    rcases le_total (x e) (x f) with h | h
    · exact pair_window hi hx hd hne hef h
    exact pair_window hi hx hd hne.symm (hef.trans (pair_comm e f)) h
  have hcut := G.support_feasible hx {v} (isNonTrivialCut_singleton hi.1 v)
  have heq : incidence G.paid v ∩ (univ.filter fun e => 0 < x e) = positive G x v := by
    ext e
    simp [positive]
  rw [Forest.singleton_cut _ G.free_loopless,Forest.singleton_cut _ G.paid_loopless,heq] at hcut
  have hfree := hi.2.1 v
  have hle : (positive G x v).card ≤ 2 := hd
  have hf : (incidence G.free v).card = 1 := by omega
  obtain ⟨e,he⟩ := card_eq_one.mp (show (positive G x v).card = 1 by omega)
  have hs := excess_positive hx v
  rw [hf,Nat.cast_one,he,sum_singleton] at hs
  have hnn := G.excess_nonneg hi.1 hx.2 v
  refine ⟨0,le_rfl,?_⟩
  intro t ht hb hir
  have hl : 1 - t ≤ x e := by linarith
  apply False.elim
  apply (mem_irregular G x t).mp hir
  refine ⟨hd,.inl ⟨hf,.inr ⟨?_,?_⟩⟩⟩
  · rw [medium_count ht,he,sum_singleton,ite_eq_right (fun h => not_lt.mpr hl h.2)]
  rw [large_count hb,he,sum_singleton,ite_eq_left hl]

end MAP.Sparse
