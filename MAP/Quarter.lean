/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.HalfBound
public import MAP.RoundRun
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rounding quarter-integral vectors in two stages

At scale four, round the odd capacities at threshold eight. The result
decodes to a feasible half-integral vector. A downward rounding of a
quarter saves two thirds in the half-integral bound. A downward rounding
of three quarters saves one third. Counting both classes gives the two
bounds at the end of Section 8.
-/

@[expose] public section
namespace MAP.Quarter

open Finset Cslib.Multigraph MAP.EvenCuts

variable {V F E : Type} (G : Network V F E) (x : E → ℝ)

def QuarterIntegral : Prop :=
  ∀ e, x e = 0 ∨ x e = 1 / 4 ∨ x e = 1 / 2 ∨ x e = 3 / 4 ∨ x e = 1

noncomputable def weight : F ⊕ E → ℕ
  | .inl _ => 4
  | .inr e => if x e = 1 then 4 else if x e = 3 / 4 then 3
    else if x e = 1 / 2 then 2 else if x e = 1 / 4 then 1 else 0

/-- Decode the paid coordinates of capacities still at scale four. -/
noncomputable def decode (z : F ⊕ E → ℕ) (e : E) : ℝ := z (.inr e) / 4

@[simp] theorem weight_free (f : F) : weight x (.inl f) = 4 := rfl

theorem weight_paid (hq : QuarterIntegral x) (e : E) :
    (↑(weight (F := F) x (.inr e)) : ℝ) = 4 * x e := by
  rcases hq e with h | h | h | h | h <;> norm_num [weight,h]

theorem decode_weight (hq : QuarterIntegral x) : decode (weight (F := F) x) = x := by
  funext e
  rw [decode,weight_paid x hq]
  ring

/-- It suffices to check a proposed half-integral decoding on the paid labels. -/
theorem decode_eq_of_double {z : F ⊕ E → ℕ} {y : E → ℝ} (hy : Half.HalfIntegral y)
    (hz : ∀ e, z (.inr e) = 2 * Half.weight (F := F) y (.inr e)) : decode z = y := by
  funext e
  rw [decode,hz,Nat.cast_mul,Nat.cast_ofNat,Half.weight_paid y hy]
  ring

variable [Fintype E]

noncomputable def lows : Finset E := univ.filter (fun e => x e = 1 / 4)

noncomputable def highs : Finset E := univ.filter (fun e => x e = 3 / 4)

@[simp] theorem mem_lows {e : E} : e ∈ lows x ↔ x e = 1 / 4 := by simp [lows]

@[simp] theorem mem_highs {e : E} : e ∈ highs x ↔ x e = 3 / 4 := by simp [highs]

theorem disjoint_levels : Disjoint (lows x) (highs x) := by
  refine disjoint_left.mpr fun e hl hh => ?_
  rw [mem_highs,(mem_lows x).mp hl] at hh
  norm_num at hh

/-- The sharper of the two bounds from the counts of odd coordinates. -/
noncomputable def price : ℝ :=
  ((Half.ones x).card : ℝ) + (2 : ℝ) / 3 * (Half.halves x).card +
    min ((5 : ℝ) / 9 * (lows x).card + (8 : ℝ) / 9 * (highs x).card)
        ((4 : ℝ) / 9 * (lows x).card + (10 : ℝ) / 9 * (highs x).card)

variable [Fintype F]

@[simp] theorem free_not_candidate (f : F) : Sum.inl f ∉ candidates (weight x) := by
  simp [weight]

@[simp] theorem paid_candidate (hq : QuarterIntegral x) (e : E) :
    Sum.inr e ∈ candidates (weight (F := F) x) ↔ x e = 1 / 4 ∨ x e = 3 / 4 := by
  rw [mem_candidates]
  rcases hq e with h | h | h | h | h <;> norm_num [weight,h]

section Cuts

variable [Fintype V] [DecidableEq V]

theorem cap_decode {z : F ⊕ E → ℕ} (hf : ∀ f, z (.inl f) = 4) (S : Finset V) :
    (cap (Half.ends G) z S : ℝ) =
      4 * ((edgeCut G.free S).card + ∑ e ∈ edgeCut G.paid S, decode z e) := by
  rw [Half.cap_ends,Nat.cast_add,Nat.cast_sum,Nat.cast_sum]
  simp only [hf,decode,Nat.cast_ofNat,sum_const,nsmul_eq_mul,div_eq_mul_inv,← sum_mul]
  ring

theorem safe (hx : G.LPFeasible x) (hq : QuarterIntegral x) :
    Safe (Half.ends G) (weight x) 8 := by
  intro S hS
  have h : (8 : ℝ) ≤ cap (Half.ends G) (weight x) S := by
    rw [cap_decode G (weight_free x),decode_weight x hq]
    linarith only [hx.2 S hS]
  exact_mod_cast h

end Cuts

variable [DecidableEq E]

theorem candidates_weight (hq : QuarterIntegral x) :
    candidates (weight (F := F) x) = (lows x ∪ highs x).map Function.Embedding.inr := by
  ext i
  cases i with
  | inl f => simp
  | inr e =>
    rw [paid_candidate x hq,← Function.Embedding.inr_apply,mem_map',mem_union,mem_lows,mem_highs]

theorem candidates_card (hq : QuarterIntegral x) :
    (candidates (weight (F := F) x)).card = (lows x).card + (highs x).card := by
  rw [candidates_weight x hq,card_map,card_union_of_disjoint (disjoint_levels x)]

variable [DecidableEq F] {D P : Finset (F ⊕ E)}

theorem change_free (hu : D ∪ P = candidates (weight x)) (f : F) :
    change (weight x) D P (.inl f) = 4 := by
  have h : Sum.inl f ∉ D ∪ P := by rw [hu]; exact free_not_candidate x f
  rw [mem_union,not_or] at h
  simp [change,h.1,h.2]

theorem decode_change (hq : QuarterIntegral x) (hu : D ∪ P = candidates (weight x)) (e : E) :
    decode (change (weight x) D P) e =
      if x e = 1 then 1 else if x e = 3 / 4 then
        (if Sum.inr e ∈ D then 1 / 2 else 1)
      else if x e = 1 / 2 then 1 / 2 else if x e = 1 / 4 then
        (if Sum.inr e ∈ D then 0 else 1 / 2)
      else 0 := by
  have ho : Sum.inr e ∈ D ∨ Sum.inr e ∈ P ↔ x e = 1 / 4 ∨ x e = 3 / 4 := by
    rw [← mem_union,hu,paid_candidate x hq]
  by_cases hd : Sum.inr e ∈ D
  · rcases ho.mp (.inl hd) with h | h <;> norm_num [decode,change,weight,h,hd]
  by_cases hp : Sum.inr e ∈ P
  · rcases ho.mp (.inr hp) with h | h <;> norm_num [decode,change,weight,h,hd,hp]
  have hn : ¬ (x e = 1 / 4 ∨ x e = 3 / 4) := fun h => (ho.mpr h).elim hd hp
  rcases hq e with h | h | h | h | h
  · norm_num [decode,change,weight,h,hd,hp]
  · exact (hn (.inl h)).elim
  · norm_num [decode,change,weight,h,hd,hp]
  · exact (hn (.inr h)).elim
  · norm_num [decode,change,weight,h,hd,hp]

theorem change_half (hq : QuarterIntegral x) (hu : D ∪ P = candidates (weight x)) :
    Half.HalfIntegral (decode (change (weight x) D P)) := by
  intro e
  rw [decode_change x hq hu]
  split_ifs <;> simp

/-- Dividing each final capacity by two gives exactly the input weights
for the half-integral algorithm. -/
theorem change_weight (hq : QuarterIntegral x) (hu : D ∪ P = candidates (weight x)) (i : F ⊕ E) :
    change (weight x) D P i = 2 * Half.weight (decode (change (weight x) D P)) i := by
  cases i with
  | inl f => rw [change_free x hu,Half.weight_free]
  | inr e =>
    have h := Half.weight_paid (F := F) _ (change_half x hq hu) e
    rw [decode] at h
    have hr : (change (weight x) D P (.inr e) : ℝ) =
        2 * Half.weight (F := F) (decode (change (weight x) D P)) (.inr e) := by
      linarith only [h]
    exact_mod_cast hr

section Feasible

variable [Fintype V] [DecidableEq V]

theorem change_feasible (hq : QuarterIntegral x) (hu : D ∪ P = candidates (weight x))
    (hs : Safe (Half.ends G) (change (weight x) D P) 8) :
    G.LPFeasible (decode (change (weight x) D P)) := by
  constructor
  · intro e
    rcases change_half x hq hu e with h | h | h <;> norm_num [h]
  intro S hS
  have hc : (8 : ℝ) ≤ cap (Half.ends G) (change (weight x) D P) S := by
    exact_mod_cast hs S hS
  rw [cap_decode G (change_free x hu)] at hc
  linarith only [hc]

theorem finished_half (hq : QuarterIntegral x) {z : F ⊕ E → ℕ}
    (hf : Finished (Half.ends G) (weight x) z 8) :
    Half.HalfIntegral (decode z) ∧ G.LPFeasible (decode z) ∧
      ∀ i, z i = 2 * Half.weight (decode z) i := by
  obtain ⟨D,P,_,hu,_,hs,rfl⟩ := hf
  exact ⟨change_half x hq hu,change_feasible G x hq hu hs,change_weight x hq hu⟩

end Feasible

/-- The labels of a given class that round down. -/
def down (A : Finset E) (D : Finset (F ⊕ E)) : Finset E :=
  A.filter fun e => Sum.inr e ∈ D

omit [Fintype E] [Fintype F] in
@[simp] theorem mem_down {A : Finset E} {e : E} :
    e ∈ down A D ↔ e ∈ A ∧ Sum.inr e ∈ D := by simp [down]

theorem down_card (hq : QuarterIntegral x) (hu : D ∪ P = candidates (weight x)) :
    D.card = (down (lows x) D).card + (down (highs x) D).card := by
  have hm : (down (lows x) D ∪ down (highs x) D).map Function.Embedding.inr = D := by
    ext i
    cases i with
    | inl f =>
      have hn : Sum.inl f ∉ D := fun h =>
        free_not_candidate x f (hu ▸ mem_union_left P h)
      simp [hn]
    | inr e =>
      rw [← Function.Embedding.inr_apply,mem_map',mem_union,mem_down,mem_down,
        mem_lows,mem_highs,Function.Embedding.inr_apply]
      have h : Sum.inr e ∈ D → x e = 1 / 4 ∨ x e = 3 / 4 := fun hd =>
        (paid_candidate x hq e).mp (hu ▸ mem_union_left P hd)
      tauto
  have hd : Disjoint (down (lows x) D) (down (highs x) D) :=
    (disjoint_levels x).mono (filter_subset _ _) (filter_subset _ _)
  have hc := congrArg Finset.card hm
  rw [card_map,card_union_of_disjoint hd] at hc
  exact hc.symm

/-- The exact saving in three times the half-integral price. -/
theorem price_balance (hq : QuarterIntegral x) (hu : D ∪ P = candidates (weight x)) :
    4 * (∑ e, decode (change (weight x) D P) e) -
        (Half.ones (decode (change (weight x) D P))).card +
        2 * ((down (lows x) D).card : ℝ) + (down (highs x) D).card =
      3 * ((Half.ones x).card : ℝ) + 2 * ((Half.halves x).card + ((lows x).card : ℝ)) +
        3 * ((highs x).card : ℝ) := by
  let y := decode (change (weight x) D P)
  have point (e : E) :
      4 * y e - (if e ∈ Half.ones y then 1 else 0 : ℝ) +
        2 * (if e ∈ down (lows x) D then 1 else 0 : ℝ) +
        (if e ∈ down (highs x) D then 1 else 0 : ℝ) =
      3 * (if e ∈ Half.ones x then 1 else 0 : ℝ) +
        2 * ((if e ∈ Half.halves x then 1 else 0 : ℝ) + (if e ∈ lows x then 1 else 0 : ℝ)) +
        3 * (if e ∈ highs x then 1 else 0 : ℝ) := by
    simp only [Half.mem_ones,Half.mem_halves,mem_down,mem_lows,mem_highs,y,decode_change x hq hu]
    by_cases hd : Sum.inr e ∈ D <;>
      rcases hq e with h | h | h | h | h <;> norm_num [h,hd]
  have hs := sum_congr (s₁ := univ) (s₂ := univ) rfl (fun e _ => point e)
  simpa only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_boole,filter_mem_eq_inter,
    univ_inter,y] using hs

private theorem two_bounds {u a l h dl dh q : ℝ} (hc : l + h ≤ 3 * (dl + dh))
    (hl : 0 ≤ dl) (hh : dh ≤ h)
    (hq : 3 * q + 2 * dl + dh ≤ 3 * u + 2 * (a + l) + 3 * h) :
    q ≤ u + 2 / 3 * (a + l) + h - 2 / 3 * dl - 1 / 3 * dh ∧
    q ≤ u + 2 / 3 * a + min (5 / 9 * l + 8 / 9 * h) (4 / 9 * l + 10 / 9 * h) := by
  constructor
  · linarith only [hq]
  · rw [← sub_le_iff_le_add']
    exact le_min (by linarith only [hq,hc,hl]) (by linarith only [hq,hc,hh])

/-- Both price inequalities hold for any second-stage result with the
half-integral guarantee, given the first-stage rounding decisions. -/
theorem round_bound (hq : QuarterIntegral x) (hu : D ∪ P = candidates (weight x))
    (hc : (candidates (weight (F := F) x)).card ≤ 3 * D.card) {Q : Finset E}
    (hb : 3 * (Q.card : ℝ) ≤ 4 * (∑ e, decode (change (weight x) D P) e) -
      (Half.ones (decode (change (weight x) D P))).card) :
    (Q.card : ℝ) ≤ (Half.ones x).card +
      (2 : ℝ) / 3 * ((Half.halves x).card + ((lows x).card : ℝ)) + (highs x).card -
      (2 : ℝ) / 3 * (down (lows x) D).card - (1 : ℝ) / 3 * (down (highs x) D).card ∧
    (Q.card : ℝ) ≤ price x := by
  apply two_bounds
  · rw [candidates_card x hq,down_card x hq hu] at hc
    exact_mod_cast hc
  · exact Nat.cast_nonneg _
  · have hh : (down (highs x) D).card ≤ (highs x).card := card_le_card (filter_subset _ _)
    exact_mod_cast hh
  · rw [← price_balance x hq hu]
    linarith only [hb]

variable [Fintype V] [DecidableEq V]

/-- A completed first stage and a second-stage cost certificate suffice
for the bound, independently of the chosen rounding moves. -/
theorem finished_bound (hq : QuarterIntegral x) {z : F ⊕ E → ℕ}
    (hf : Finished (Half.ends G) (weight x) z 8) {Q : Finset E}
    (hb : 3 * (Q.card : ℝ) ≤ 4 * (∑ e, decode z e) - (Half.ones (decode z)).card) :
    (Q.card : ℝ) ≤ price x := by
  obtain ⟨D,P,_,hu,hc,_,rfl⟩ := hf
  exact (round_bound x hq hu hc hb).2

/-- The two algorithms can exchange an independently encoded half-integral
vector, provided its doubled weights agree on the paid labels. -/
theorem finished_correct (hq : QuarterIntegral x) {z : F ⊕ E → ℕ}
    (hf : Finished (Half.ends G) (weight x) z 8) {y : E → ℝ}
    (hy : Half.HalfIntegral y) (hz : ∀ e, z (.inr e) = 2 * Half.weight (F := F) y (.inr e)) :
    G.LPFeasible y ∧
      ∀ Q : Finset E, 3 * (Q.card : ℝ) ≤ 4 * (∑ e, y e) - (Half.ones y).card →
        (Q.card : ℝ) ≤ price x := by
  rw [← decode_eq_of_double hy hz]
  exact ⟨(finished_half G x hq hf).2.1,fun _ hb => finished_bound G x hq hf hb⟩

/-- The quarter-integral corollary for arbitrary mandatory edges. -/
theorem quarter_integral_bound (hx : G.LPFeasible x) (hq : QuarterIntegral x) :
    ∃ Q : Finset E, G.Feasible Q ∧ (Q.card : ℝ) ≤ price x := by
  obtain ⟨D,P,_,hu,hc,hs⟩ := round_even (safe G x hx hq) (by decide)
  obtain ⟨Q,hf,_,hb⟩ := Half.half_integral_bound G _
    (change_feasible G x hq hu hs) (change_half x hq hu)
  exact ⟨Q,hf,(round_bound x hq hu hc hb).2⟩

end MAP.Quarter
