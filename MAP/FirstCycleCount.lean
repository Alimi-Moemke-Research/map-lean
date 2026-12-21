/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.EvenCuts
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Counting the two matchings on the first alternating cycle

In a matching covering a set of vertices, each internal edge contributes
two endpoints and each crossing edge contributes one. Thus two matchings
covering the same set have equal size and the same cut parity.
-/

@[expose] public section
namespace MAP.FirstCycle

open Finset MAP.EvenCuts Cslib.Multigraph

variable {V L : Type}

/-- The chosen labels form a perfect matching of exactly the vertices in C. -/
structure Covers (ends : L → Sym2 V) (D : Finset L) (C : Finset V) : Prop where
  inside : ∀ e ∈ D, ∀ v ∈ ends e, v ∈ C
  once : ∀ v ∈ C, ∃! e, e ∈ D ∧ v ∈ ends e

variable [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]
    {ends : L → Sym2 V} {D : Finset L} {C : Finset V}
    (h : Covers ends D C) (hloop : ∀ e, ¬ (ends e).IsDiag)

include h in
omit [Fintype V] [Fintype L] [DecidableEq L] in
private theorem count_endpoints (T : Finset V) :
    (C ∩ T).card = ∑ e ∈ D, ((ends e).toFinset.filter fun v => v ∈ T).card := by
  classical
  calc
    _ = ∑ v ∈ C ∩ T, ∑ e ∈ D, if v ∈ ends e then 1 else 0 := by
      rw [show (C ∩ T).card = ∑ _v ∈ C ∩ T, (1 : ℕ) by simp]
      refine sum_congr rfl ?_
      intro v hv
      obtain ⟨e,he,hu⟩ := h.once v (mem_inter.mp hv).1
      rw [sum_eq_single_of_mem e he.1]
      · simp [he.2]
      · intro f hf hne
        exact ite_eq_right (fun h => hne (hu f ⟨hf,h⟩))
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro e he
      rw [sum_boole,Nat.cast_id]
      congr 1
      ext v
      rw [mem_filter,mem_inter,mem_filter,Sym2.mem_toFinset]
      exact ⟨fun hv => ⟨hv.2,hv.1.2⟩,fun hv => ⟨⟨h.inside e he v hv.1,hv.2⟩,hv.1⟩⟩

include hloop in
private theorem count_one (T : Finset V) (e : L) :
    ((ends e).toFinset.filter fun v => v ∈ T).card =
      (if e ∈ edgeCut ends T then 1 else 0) +
        2 * (if (ends e).toFinset ⊆ T then 1 else 0) := by
  obtain ⟨a,b,he⟩ : ∃ a b, ends e = s(a,b) := by
    obtain ⟨a,b⟩ := ends e
    exact ⟨a,b,rfl⟩
  have hn : a ≠ b := by simpa [he,Sym2.mk_isDiag_iff] using hloop e
  have hf : (ends e).toFinset = {a,b} := by
    ext v
    simp [he,Sym2.mem_iff]
  rw [hf]
  simp only [mem_cut_of_eq he,insert_subset_iff,singleton_subset_iff]
  by_cases ha : a ∈ T <;> by_cases hb : b ∈ T <;> simp [ha,hb,filter_insert,filter_singleton,hn]

include h hloop in
theorem Covers.count (T : Finset V) :
    (C ∩ T).card = (edgeCut ends T ∩ D).card +
      2 * (D.filter fun e => (ends e).toFinset ⊆ T).card := by
  rw [count_endpoints h T]
  simp only [count_one hloop,sum_add_distrib,← mul_sum,sum_boole,Nat.cast_id]
  rw [filter_mem_eq_inter,inter_comm D]

include h hloop in
omit [Fintype L] [DecidableEq L] in
theorem Covers.card : C.card = 2 * D.card := by
  have he := count_endpoints h univ
  simp only [inter_univ,mem_univ,filter_true,Sym2.card_toFinset_of_not_isDiag _ (hloop _),
    sum_const,smul_eq_mul] at he
  exact he.trans (Nat.mul_comm _ _)

end MAP.FirstCycle
