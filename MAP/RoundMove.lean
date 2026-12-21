/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.EvenCuts
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Rounding odd capacities by local moves

A move lowers one or two odd capacities and raises at most twice as many
others. Every selected label becomes even and is never selected again.
The cut balance records both changes without subtraction. A single
deletion needs compensation only on tight cuts.
-/

@[expose] public section
namespace MAP.EvenCuts

open Finset Cslib.Multigraph

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : E → Sym2 V) (w : E → ℕ) (k : ℕ)

/-- Decrease D and promote P, preserving the fixed even parts. -/
def change (D P : Finset E) (e : E) : ℕ :=
  if e ∈ D then w e - 1 else if e ∈ P then w e + 1 else w e

/-- An admissible local move of Lemma 8.1. -/
structure Move (D P : Finset E) : Prop where
  down : D ⊆ candidates w
  up : P ⊆ candidates w
  disjoint : Disjoint D P
  size : D.card = 1 ∨ D.card = 2
  cost : P.card ≤ 2 * D.card
  safe : Safe G (change w D P) k

/-- Exact change on each cut, including trivial cuts. -/
theorem cap_change (D P : Finset E) (hd : D ⊆ candidates w) (hdis : Disjoint D P)
    (S : Finset V) :
    cap G (change w D P) S + (edgeCut G S ∩ D).card =
      cap G w S + (edgeCut G S ∩ P).card := by
  have count (R : Finset E) :
      (edgeCut G S ∩ R).card = ∑ e ∈ edgeCut G S, if e ∈ R then 1 else 0 := by
    rw [← sum_filter,filter_mem_eq_inter]
    simp
  unfold cap
  rw [count,count,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases he : e ∈ D
  · have odd : w e % 2 = 1 := (mem_filter.mp (hd he)).2
    rw [change,ite_eq_left he,ite_eq_left he,ite_eq_right (disjoint_left.mp hdis he)]
    omega
  · simp only [change,ite_eq_right he,add_zero]
    split <;> simp

/-- To delete one candidate it suffices to hit all the tight cuts
through it with the promoted labels. -/
theorem move_single (hs : Safe G w k) {e : E} {P : Finset E}
    (he : e ∈ candidates w) (hp : P ⊆ candidates w) (hne : e ∉ P) (hsize : P.card ≤ 2)
    (hcover : ∀ S, Tight G w k S → e ∈ edgeCut G S → (edgeCut G S ∩ P).Nonempty) :
    Move G w k {e} P := by
  have hd := singleton_subset_iff.mpr he
  have hdis := disjoint_singleton_left.mpr hne
  refine ⟨hd,hp,hdis,.inl (card_singleton _),by simpa using hsize,?_⟩
  intro S hS
  have hb := cap_change G w {e} P hd hdis S
  have hmin := hs S hS
  by_cases h : e ∈ edgeCut G S
  · rw [inter_singleton_of_mem h,card_singleton] at hb
    by_cases ht : cap G w S = k
    · have hpos := card_pos.mpr (hcover S ⟨hS,ht⟩ h)
      omega
    · omega
  · rw [inter_singleton_of_notMem h,card_empty] at hb
    omega

/-- A move removes exactly its chosen labels from the candidate set. -/
theorem candidates_change (D P : Finset E) (hd : D ⊆ candidates w) (hp : P ⊆ candidates w) :
    candidates (change w D P) = candidates w \ (D ∪ P) := by
  ext e
  rw [mem_candidates,mem_sdiff,mem_candidates,mem_union]
  by_cases he : e ∈ D
  · have odd : w e % 2 = 1 := (mem_filter.mp (hd he)).2
    simp [change,he]
    omega
  by_cases he' : e ∈ P
  · have odd : w e % 2 = 1 := (mem_filter.mp (hp he')).2
    simp [change,he,he']
    omega
  simp [change,he,he']

omit [Fintype E] in
/-- Changes supported on disjoint sets of labels accumulate by union. -/
theorem change_union {D P D' P' : Finset E} (h : Disjoint (D ∪ P) (D' ∪ P')) :
    change (change w D P) D' P' = change w (D ∪ D') (P ∪ P') := by
  funext e
  by_cases he : e ∈ D ∪ P
  · have h' := disjoint_left.mp h he
    rw [mem_union,not_or] at h'
    simp [change,h'.1,h'.2]
  · rw [mem_union,not_or] at he
    simp [change,he.1,he.2]

/-- Every local move strictly decreases the candidate count. -/
theorem Move.decrease {G : E → Sym2 V} {w : E → ℕ} {k : ℕ} {D P : Finset E}
    (m : Move G w k D P) :
    (candidates (change w D P)).card < (candidates w).card := by
  rw [candidates_change w D P m.down m.up]
  apply card_lt_card
  apply sdiff_ssubset (union_subset m.down m.up)
  exact (card_pos.mp (by have := m.size; omega : 0 < D.card)).mono subset_union_left

/-- Assuming that every nonempty candidate set admits a move, round
all candidates while lowering at least a third of them. -/
theorem round_of_moves (G : E → Sym2 V) (w : E → ℕ) (k : ℕ) (hs : Safe G w k)
    (hstep : ∀ z, Safe G z k → (candidates z).Nonempty → ∃ D P, Move G z k D P) :
    ∃ D P, Disjoint D P ∧ D ∪ P = candidates w ∧
      (candidates w).card ≤ 3 * D.card ∧ Safe G (change w D P) k := by
  by_cases hn : (candidates w).Nonempty
  · obtain ⟨D,P,m⟩ := hstep w hs hn
    obtain ⟨D',P',hd',hu',hb',hs'⟩ := round_of_moves G (change w D P) k m.safe hstep
    have hc := candidates_change w D P m.down m.up
    have hr : Disjoint (D ∪ P) (D' ∪ P') := by
      rw [hu',hc]
      exact disjoint_sdiff_self_right
    have hsub := union_subset m.down m.up
    refine ⟨D ∪ D',P ∪ P',?_,?_,?_,?_⟩
    · exact disjoint_union_left.mpr
        ⟨disjoint_union_right.mpr ⟨m.disjoint,hr.mono subset_union_left subset_union_right⟩,
         disjoint_union_right.mpr ⟨hr.symm.mono subset_union_left subset_union_right,hd'⟩⟩
    · calc
        D ∪ D' ∪ (P ∪ P') = D ∪ P ∪ (D' ∪ P') := by ac_rfl
        _ = candidates w := by rw [hu',hc,union_sdiff_of_subset hsub]
    · have hcount := card_sdiff_add_card_eq_card hsub
      rw [← hc,card_union_of_disjoint m.disjoint] at hcount
      rw [card_union_of_disjoint (hr.mono subset_union_left subset_union_left)]
      have := m.cost
      omega
    · rwa [change_union w hr] at hs'
  · have he := not_nonempty_iff_eq_empty.mp hn
    refine ⟨∅,∅,by simp,by simp [he],by simp [he],?_⟩
    rwa [show change w ∅ ∅ = w by funext e; simp [change]]
termination_by (candidates w).card
decreasing_by exact m.decrease

end MAP.EvenCuts
