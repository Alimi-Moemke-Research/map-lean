/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Spec
public import MAP.RoundMove
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reduction of half-integral augmentation to even cut rounding

Scale the free and paid values by two and keep the two label types
disjoint. The odd labels are precisely the half-links. Once they are
all rounded, each free label and each purchased link has capacity two,
and all other labels have capacity zero.
-/

@[expose] public section
namespace MAP.Half

open Finset Cslib.Multigraph MAP.EvenCuts

variable {V F E : Type} (G : Network V F E) (x : E → ℝ)

def HalfIntegral : Prop := ∀ e, x e = 0 ∨ x e = 1 / 2 ∨ x e = 1

def ends : F ⊕ E → Sym2 V := Sum.elim G.free G.paid

noncomputable def weight : F ⊕ E → ℕ
  | .inl _ => 2
  | .inr e => if x e = 1 / 2 then 1 else if x e = 1 then 2 else 0

@[simp] theorem weight_free (f : F) : weight x (.inl f) = 2 := rfl

theorem weight_paid (hx : HalfIntegral x) (e : E) :
    (↑(weight (F := F) x (.inr e)) : ℝ) = 2 * x e := by
  rcases hx e with h | h | h <;> norm_num [weight,h]

variable [Fintype E]

noncomputable def ones : Finset E := univ.filter (fun e => x e = 1)

noncomputable def halves : Finset E := univ.filter (fun e => x e = 1 / 2)

@[simp] theorem mem_ones {e : E} : e ∈ ones x ↔ x e = 1 := by simp [ones]

@[simp] theorem mem_halves {e : E} : e ∈ halves x ↔ x e = 1 / 2 := by simp [halves]

theorem sum_values (hh : HalfIntegral x) :
    ∑ e, x e = ((ones x).card : ℝ) + (halves x).card / 2 := by
  have he (e : E) : x e = (if x e = 1 then 1 else 0 : ℝ) +
      (if x e = 1 / 2 then 1 else 0 : ℝ) / 2 := by
    rcases hh e with h | h | h <;> norm_num [h]
  calc
    _ = ∑ e, ((if x e = 1 then 1 else 0 : ℝ) +
        (if x e = 1 / 2 then 1 else 0 : ℝ) / 2) := sum_congr rfl fun e _ => he e
    _ = _ := by
      unfold ones halves
      simp only [sum_add_distrib,div_eq_mul_inv,← sum_mul,sum_boole]

variable [Fintype F]

@[simp] theorem free_not_candidate (f : F) : Sum.inl f ∉ candidates (weight x) := by
  simp [weight]

@[simp] theorem paid_candidate (e : E) :
    Sum.inr e ∈ candidates (weight (F := F) x) ↔ x e = 1 / 2 := by
  rw [mem_candidates,weight]
  split_ifs <;> simp_all

theorem candidates_weight :
    candidates (weight (F := F) x) = (halves x).map Function.Embedding.inr := by
  ext e
  cases e with
  | inl f => simp
  | inr e => rw [paid_candidate,← mem_halves,← Function.Embedding.inr_apply,mem_map']

theorem candidates_card :
    (candidates (weight (F := F) x)).card = (halves x).card := by
  rw [candidates_weight,card_map]

section Cuts

variable [Fintype V] [DecidableEq V]

theorem cut_ends (S : Finset V) :
    edgeCut (ends G) S = (edgeCut G.free S).disjSum (edgeCut G.paid S) := by
  ext e
  cases e with
  | inl f => rw [inl_mem_disjSum]; simp only [mem_edgeCut,ends,Sum.elim_inl]
  | inr e => rw [inr_mem_disjSum]; simp only [mem_edgeCut,ends,Sum.elim_inr]

theorem cap_ends (w : F ⊕ E → ℕ) (S : Finset V) :
    cap (ends G) w S = (∑ f ∈ edgeCut G.free S, w (.inl f)) +
      ∑ e ∈ edgeCut G.paid S, w (.inr e) := by
  rw [cap,cut_ends,sum_disjSum]

theorem cap_weight (hh : HalfIntegral x) (S : Finset V) :
    (cap (ends G) (weight x) S : ℝ) =
      2 * ((edgeCut G.free S).card + ∑ e ∈ edgeCut G.paid S, x e) := by
  rw [cap_ends,Nat.cast_add,Nat.cast_sum,Nat.cast_sum]
  simp only [weight_free,weight_paid (F := F) x hh,Nat.cast_ofNat,sum_const,nsmul_eq_mul,
    ← mul_sum]
  ring

/-- This reduction does not need the free labels to form a matching. -/
theorem safe (hx : G.LPFeasible x) (hh : HalfIntegral x) : Safe (ends G) (weight x) 4 := by
  intro S hS
  have h : (4 : ℝ) ≤ cap (ends G) (weight x) S := by
    rw [cap_weight G x hh]
    linarith [hx.2 S hS]
  exact_mod_cast h

end Cuts


/-! ## Recovering the purchased links -/

variable [DecidableEq F] [DecidableEq E]

noncomputable def purchase (D P : Finset (F ⊕ E)) : Finset E :=
  univ.filter (fun e => 2 ≤ change (weight x) D P (.inr e))

variable {D P : Finset (F ⊕ E)}

omit [Fintype F] in
theorem purchase_iff {e : E} :
    e ∈ purchase x D P ↔ 2 ≤ change (weight x) D P (.inr e) := by
  simp [purchase]

theorem change_free (hu : D ∪ P = candidates (weight x)) (f : F) :
    change (weight x) D P (.inl f) = 2 := by
  have he : Sum.inl f ∉ D ∪ P := by rw [hu]; exact free_not_candidate x f
  rw [mem_union,not_or] at he
  simp [change,he.1,he.2]

theorem change_paid (hd : Disjoint D P) (hu : D ∪ P = candidates (weight x)) (e : E) :
    change (weight x) D P (.inr e) = if e ∈ ones x ∨ Sum.inr e ∈ P then 2 else 0 := by
  have h : Sum.inr e ∈ D ∪ P ↔ x e = 1 / 2 := by rw [hu,paid_candidate]
  by_cases hD : Sum.inr e ∈ D
  · have hh := h.mp (mem_union_left _ hD)
    have hP := disjoint_left.mp hd hD
    norm_num [change,hD,hP,weight,hh]
  by_cases hP : Sum.inr e ∈ P
  · have hh := h.mp (mem_union_right _ hP)
    simp [change,hD,hP,weight,hh]
  have hne : x e ≠ 1 / 2 := fun he => (mem_union.mp (h.mpr he)).elim hD hP
  simp only [change,hD,hP,ite_false,weight,hne,mem_ones,or_false]

theorem mem_purchase (hd : Disjoint D P) (hu : D ∪ P = candidates (weight x)) {e : E} :
    e ∈ purchase x D P ↔ e ∈ ones x ∨ Sum.inr e ∈ P := by
  rw [purchase_iff,change_paid x hd hu]
  split <;> simp_all

theorem map_purchase (hd : Disjoint D P) (hu : D ∪ P = candidates (weight x)) :
    (purchase x D P).map Function.Embedding.inr = (ones x).map Function.Embedding.inr ∪ P := by
  ext i
  cases i with
  | inl f =>
    have hp : Sum.inl f ∉ P := fun hf => free_not_candidate x f (hu ▸ mem_union_right D hf)
    simp [hp]
  | inr e =>
    rw [mem_union,← Function.Embedding.inr_apply,mem_map',mem_map']
    exact mem_purchase x hd hu

theorem purchase_card (hd : Disjoint D P) (hu : D ∪ P = candidates (weight x)) :
    (purchase x D P).card = (ones x).card + P.card := by
  have hdis : Disjoint ((ones x).map Function.Embedding.inr) P := by
    refine disjoint_left.mpr fun i hi hp => ?_
    obtain ⟨e,he,rfl⟩ := mem_map.mp hi
    have hc : Sum.inr e ∈ candidates (weight (F := F) x) := hu ▸ mem_union_right D hp
    have hh := (paid_candidate x e).mp hc
    rw [mem_ones,hh] at he
    norm_num at he
  rw [← card_map (s := purchase x D P) (Function.Embedding.inr (α := F)),
    map_purchase x hd hu,card_union_of_disjoint hdis,card_map]

theorem purchase_bound (hd : Disjoint D P) (hu : D ∪ P = candidates (weight x))
    (hb : (candidates (weight (F := F) x)).card ≤ 3 * D.card) :
    (purchase x D P).card ≤ (ones x).card + 2 * (halves x).card / 3 := by
  have h := congrArg Finset.card hu
  rw [card_union_of_disjoint hd,candidates_card] at h
  rw [candidates_card] at hb
  rw [purchase_card x hd hu]
  omega


omit [DecidableEq E] in
/-- The extra saving over the factor 4/3 is one third of the number
of coordinates initially equal to one. -/
theorem real_bound (hh : HalfIntegral x) {Q : Finset E}
    (hb : Q.card ≤ (ones x).card + 2 * (halves x).card / 3) :
    3 * (Q.card : ℝ) ≤ 4 * (∑ e, x e) - (ones x).card := by
  have hn : 3 * Q.card ≤ 3 * (ones x).card + 2 * (halves x).card := by omega
  have h : 3 * (Q.card : ℝ) ≤ 3 * (ones x).card + 2 * (halves x).card := by exact_mod_cast hn
  rw [sum_values x hh]
  linarith

variable [Fintype V] [DecidableEq V]

/-- Decoding the changed capacities divides every cut value by two. -/
theorem cap_purchase (hd : Disjoint D P) (hu : D ∪ P = candidates (weight x)) (S : Finset V) :
    cap (ends G) (change (weight x) D P) S =
      2 * ((edgeCut G.free S).card + (edgeCut G.paid S ∩ purchase x D P).card) := by
  have h (e : E) : change (weight x) D P (.inr e) =
      if e ∈ purchase x D P then 2 else 0 := by
    simp only [change_paid x hd hu,mem_purchase x hd hu]
  rw [cap_ends]
  simp only [change_free x hu,h,← sum_filter,filter_mem_eq_inter,sum_const,smul_eq_mul]
  omega

theorem purchase_feasible (hd : Disjoint D P) (hu : D ∪ P = candidates (weight x))
    (hs : Safe (ends G) (change (weight x) D P) 4) :
    G.Feasible (purchase x D P) := by
  intro S hS
  have hc := hs S hS
  rw [cap_purchase G x hd hu] at hc
  omega

/-- A valid rounding of the odd capacities gives the claimed integer
bound on the number of purchased links, for arbitrary free edges. -/
theorem round_correct (hh : HalfIntegral x) (hd : Disjoint D P)
    (hu : D ∪ P = candidates (weight x))
    (hb : (candidates (weight (F := F) x)).card ≤ 3 * D.card)
    (hs : Safe (ends G) (change (weight x) D P) 4) :
    G.Feasible (purchase x D P) ∧
    (purchase x D P).card ≤ (ones x).card + 2 * (halves x).card / 3 ∧
    3 * ((purchase x D P).card : ℝ) ≤ 4 * (∑ e, x e) - (ones x).card := by
  have hn := purchase_bound x hd hu hb
  exact ⟨purchase_feasible G x hd hu hs,hn,real_bound x hh hn⟩

/-- The half-integral guarantee only needs the move lemma at threshold four. -/
theorem of_moves (hx : G.LPFeasible x) (hh : HalfIntegral x)
    (hstep : ∀ z, Safe (ends G) z 4 → (candidates z).Nonempty →
      ∃ D P, Move (ends G) z 4 D P) :
    ∃ Q : Finset E, G.Feasible Q ∧ Q.card ≤ (ones x).card + 2 * (halves x).card / 3 ∧
      3 * (Q.card : ℝ) ≤ 4 * (∑ e, x e) - (ones x).card := by
  obtain ⟨D,P,hd,hu,hb,hs⟩ := round_of_moves _ _ _ (safe G x hx hh) hstep
  exact ⟨_,round_correct G x hh hd hu hb hs⟩

end MAP.Half
