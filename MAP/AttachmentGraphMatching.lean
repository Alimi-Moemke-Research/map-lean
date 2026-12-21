/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.AttachmentGraphFull
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
# The free labels of all expanded instances form a perfect matching
-/

@[expose] public section
namespace MAP.Attachment.Graph

open Expanded Finset Cslib.Multigraph

variable {k : ℕ} {s : ℕ → Choice}

def owner : Vertex k s → Free k s
  | .inl i =>
    if h : i.val = 0 then .inl 0
    else if h' : i.val ≤ k then .inr (.inl ⟨i.val-1,by omega⟩)
    else .inl (Fin.last k)
  | .inr (r,c) =>
    if r.2.val = 0 ∧ c ≠ 0 then
      if c = 1 then .inl r.1.castSucc else .inl r.1.succ
    else if h : (choice s r.1.val).drop then .inr (.inl r.1)
    else if r.2.val = 1 ∧ c = 0 then .inr (.inl r.1)
    else .inr (.inr (⟨r.1,h⟩,c))

theorem owner_left (i : Fin (k+1)) : owner (left s i) = .inl i := by
  unfold left
  split
  next h => simp [owner,Fin.ext_iff,h]
  next h =>
    simp [owner,Fin.ext_iff]
    omega

theorem owner_right (i : Fin (k+1)) : owner (right s i) = .inl i := by
  unfold right
  split
  next h => simp [owner,Fin.ext_iff,h]
  next h => simp [owner]

theorem owner_lower (i : Fin k) : owner (lower s i) = .inr (.inl i) := by
  unfold lower
  split
  next h => simp [owner,h]
  next h => simp [owner,h]

theorem owner_upper (i : Arms k s) (c : Fin 3) : owner (upper i c) = .inr (.inr (i,c)) := by
  by_cases h : c = 0
  · simp [upper,h,owner,spine,corner,i.property]
  · simp [upper,h,owner,i.property]

theorem owner_of_mem {v : Vertex k s} {e : Free k s} (h : v ∈ free e) : owner v = e := by
  rcases e with i | i | ⟨i,c⟩
  · rw [free,Sym2.mem_iff] at h
    rcases h with rfl | rfl
    · exact owner_left i
    · exact owner_right i
  · rw [free,Sym2.mem_iff] at h
    rcases h with rfl | rfl
    · simp [owner,i.isLt]
    · exact owner_lower i
  · rw [free,Sym2.mem_iff] at h
    rcases h with rfl | rfl
    · simp [owner,i.property]
    · exact owner_upper i c

theorem matching (k : ℕ) (s : ℕ → Choice) : (network k s).FreeMatching := by
  intro v
  refine card_le_one.mpr ?_
  intro a ha b hb
  exact (owner_of_mem (mem_incidence.mp ha).1).symm.trans
    (owner_of_mem (mem_incidence.mp hb).1)

theorem card_tri (k : ℕ) (s : ℕ → Choice) :
    Fintype.card (Tri k s) = k + 2 * Fintype.card (Arms k s) := by
  have ht (i : Fin k) : Fintype.card (Slots s i) =
      1 + (if ¬(choice s i.val).drop then 2 else 0) := by
    rw [Fintype.card_subtype]
    by_cases h : (choice s i.val).drop <;> simp [h,Choice.present]
    decide
  rw [Fintype.card_sigma]
  simp only [ht,sum_add_distrib,← sum_filter,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul,mul_one]
  rw [Nat.mul_comm 2,Fintype.card_subtype]

theorem card_free (k : ℕ) (s : ℕ → Choice) :
    2 * Fintype.card (Free k s) = Fintype.card (Vertex k s) := by
  simp only [Free,Vertex,Fintype.card_sum,Fintype.card_prod,card_tri,Fintype.card_fin]
  omega

theorem covered (k : ℕ) (s : ℕ → Choice) :
    (univ : Finset (Free k s)).biUnion (fun e => (free e).toFinset) = univ := by
  have hd : (Set.univ : Set (Free k s)).PairwiseDisjoint (fun e => (free e).toFinset) := by
    intro e _ d _ hne
    refine disjoint_left.mpr fun v he hd => hne ?_
    exact (owner_of_mem (Sym2.mem_toFinset.mp he)).symm.trans
      (owner_of_mem (Sym2.mem_toFinset.mp hd))
  refine eq_of_subset_of_card_le (subset_univ _) ?_
  rw [card_biUnion (by simpa only [coe_univ] using hd)]
  simp only [Sym2.card_toFinset_of_not_isDiag _ (free_loopless _),sum_const,card_univ,
    smul_eq_mul,← card_free k s]
  exact le_of_eq (Nat.mul_comm ..)

theorem perfect (v : Vertex k s) : (incidence (network k s).free v).card = 1 := by
  have hv := mem_univ v
  rw [← covered k s] at hv
  obtain ⟨e,_,he⟩ := mem_biUnion.mp hv
  have hm : e ∈ incidence (network k s).free v :=
    mem_incidence.mpr ⟨Sym2.mem_toFinset.mp he,free_loopless e⟩
  exact le_antisymm (matching k s v) (card_pos.mpr ⟨e,hm⟩)

theorem instance_ok (hk : 2 ≤ k) (s : ℕ → Choice) : (network k s).IsInstance := by
  refine ⟨?_,matching k s,?_⟩
  · simp only [Vertex,Fintype.card_sum,Fintype.card_fin]
    omega
  · obtain ⟨P,hP,_⟩ := purchase hk s
    intro S hS
    exact (hP S hS).trans (Nat.add_le_add_left (card_le_card
      (inter_subset_inter_left (subset_univ P))) _)

end MAP.Attachment.Graph
