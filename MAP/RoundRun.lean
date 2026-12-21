/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.RoundMove
import Mathlib.Logic.Function.Iterate

/-!
# Bounded iteration of rounding moves

The final capacities record one decision for each initially odd label.
Every intermediate move removes at least one such label. A fixed number
of iterations therefore suffices, allowing extra steps that keep the
capacities unchanged once all labels have even capacity.
-/

@[expose] public section
namespace MAP.EvenCuts

open Finset

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- A completed rounding lowers at least one third of the initially odd labels. -/
def Finished (G : E → Sym2 V) (w z : E → ℕ) (k : ℕ) : Prop :=
  ∃ D P, Disjoint D P ∧ D ∪ P = candidates w ∧
    (candidates w).card ≤ 3 * D.card ∧ Safe G z k ∧ z = change w D P

variable {G : E → Sym2 V} {w z : E → ℕ} {k : ℕ}

theorem Finished.refl (hs : Safe G w k) (he : candidates w = ∅) :
    Finished G w w k := by
  refine ⟨∅,∅,by simp,by simp [he],by simp [he],hs,?_⟩
  funext e
  simp [change]

/-- A move and all subsequent decisions concern disjoint sets of labels. -/
theorem Finished.prepend {D P : Finset E} (m : Move G w k D P)
    (h : Finished G (change w D P) z k) : Finished G w z k := by
  obtain ⟨D',P',hd,hu,hb,hs,hz⟩ := h
  have hc := candidates_change w D P m.down m.up
  have hdis : Disjoint (D ∪ P) (D' ∪ P') := by
    rw [hu,hc]
    exact disjoint_sdiff_self_right
  have hsub := union_subset m.down m.up
  refine ⟨D ∪ D',P ∪ P',?_,?_,?_,hs,hz.trans (change_union w hdis)⟩
  · exact disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨m.disjoint,hdis.mono subset_union_left subset_union_right⟩,
       disjoint_union_right.mpr ⟨hdis.symm.mono subset_union_left subset_union_right,hd⟩⟩
  · calc
      D ∪ D' ∪ (P ∪ P') = D ∪ P ∪ (D' ∪ P') := by ac_rfl
      _ = candidates w := by rw [hu,hc,union_sdiff_of_subset hsub]
  have hcount := card_sdiff_add_card_eq_card hsub
  rw [← hc,card_union_of_disjoint m.disjoint] at hcount
  rw [card_union_of_disjoint (hdis.mono subset_union_left subset_union_left)]
  have := m.cost
  omega

theorem Finished.safe (h : Finished G w z k) : Safe G z k := by
  obtain ⟨_,_,_,_,_,hs,_⟩ := h
  exact hs

theorem Finished.no_candidates (h : Finished G w z k) : candidates z = ∅ := by
  obtain ⟨D,P,_,hu,_,_,rfl⟩ := h
  have hd : D ⊆ candidates w := subset_union_left.trans hu.le
  have hp : P ⊆ candidates w := subset_union_right.trans hu.le
  rw [candidates_change w D P hd hp,hu,sdiff_self]
  rfl

/-- The state may contain auxiliary data. Its invariant and the decoded
capacities suffice to certify any implementation of the local move. -/
theorem finish_iterate {α : Type*} (G : E → Sym2 V) (k : ℕ)
    (step : α → α) (weight : α → E → ℕ) (invariant : α → Prop)
    (hstep : ∀ s, invariant s → Safe G (weight s) k → invariant (step s) ∧
      (if candidates (weight s) = ∅ then weight (step s) = weight s
       else ∃ D P, Move G (weight s) k D P ∧ weight (step s) = change (weight s) D P))
    (s : α) (n : ℕ) (hi : invariant s) (hs : Safe G (weight s) k)
    (hn : (candidates (weight s)).card ≤ n) :
    invariant (step^[n] s) ∧ Finished G (weight s) (weight (step^[n] s)) k := by
  induction n generalizing s with
  | zero =>
    exact ⟨hi,Finished.refl hs (card_eq_zero.mp (Nat.eq_zero_of_le_zero hn))⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨hi',hmove⟩ := hstep s hi hs
    split at hmove
    next he =>
      have hs' : Safe G (weight (step s)) k := by rwa [hmove]
      have hn' : (candidates (weight (step s))).card ≤ n := by simp [hmove,he]
      obtain ⟨hi'',hf⟩ := ih (step s) hi' hs' hn'
      rw [hmove] at hf
      exact ⟨hi'',hf⟩
    next =>
      obtain ⟨D,P,m,hw⟩ := hmove
      have hs' : Safe G (weight (step s)) k := by rw [hw]; exact m.safe
      have hn' : (candidates (weight (step s))).card ≤ n := by
        rw [hw]
        have := m.decrease
        omega
      obtain ⟨hi'',hf⟩ := ih (step s) hi' hs' hn'
      rw [hw] at hf
      exact ⟨hi'',Finished.prepend m hf⟩

end MAP.EvenCuts
