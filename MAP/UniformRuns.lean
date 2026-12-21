/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.UniformQuarter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bounded search for uniform-demand rounding

The input gives an ordering of all labels and a cut test for arbitrary
natural capacities. Each step searches at most (n + 1)^6 trials, where
n is the length of the ordering. Each pass makes as many steps as there
are paid labels. The routines use integer capacities throughout.

The bounds concern the number of trials, not a bit-cost implementation
of minimum cut.
-/

@[expose] public section
namespace MAP.UniformRuns

open Finset MAP.EvenCuts

variable {V I : Type} [DecidableEq I]

/-- Every subset of size at most r occurs, possibly more than once. -/
def choices (l : List I) : ℕ → List (Finset I)
  | 0 => [∅]
  | r + 1 =>
    ((∅ :: l.map (fun i => ({i} : Finset I))) ×ˢ (choices l r)).map
      (fun p => p.1 ∪ p.2)

theorem choices_length (l : List I) (r : ℕ) :
    (choices l r).length = (l.length + 1) ^ r := by
  induction r with
  | zero => simp [choices]
  | succ r ih => simp only [choices,List.length_map,List.length_product,List.length_cons,ih,
      pow_succ',Nat.add_one]

theorem choices_complete {l : List I} (hl : ∀ i, i ∈ l) (r : ℕ) (D : Finset I)
    (hD : D.card ≤ r) : D ∈ choices l r := by
  induction r generalizing D with
  | zero =>
    have hd := card_eq_zero.mp (Nat.eq_zero_of_le_zero hD)
    simp [hd,choices]
  | succ r ih =>
    rw [choices,List.mem_map]
    by_cases h : D.Nonempty
    · obtain ⟨i,hi⟩ := h
      have hm : (D.erase i).card ≤ r := by rw [card_erase_of_mem hi]; omega
      exact ⟨({i}, D.erase i), List.mem_product.mpr ⟨List.mem_cons.mpr
        (.inr (List.mem_map.mpr ⟨i,hl i,rfl⟩)),ih _ hm⟩, by simp [insert_erase hi]⟩
    · have he := not_nonempty_iff_eq_empty.mp h
      exact ⟨(∅, D), List.mem_product.mpr ⟨List.mem_cons.mpr (.inl rfl),
        ih _ (by simp [he])⟩, by simp⟩

def trials (l : List I) : List (Finset I × Finset I) :=
  choices l 2 ×ˢ choices l 4

theorem trials_length (l : List I) : (trials l).length = (l.length + 1) ^ 6 := by
  rw [trials,List.length_product,choices_length,choices_length,← pow_add]

variable [Fintype I]

/-- The oracle answers a decision question at threshold k for the changed capacities. -/
def legal (test : ℕ → (I → ℕ) → Bool) (k : ℕ) (w : I → ℕ)
    (p : Finset I × Finset I) : Bool :=
  decide (p.1 ⊆ candidates w ∧ p.2 ⊆ candidates w ∧ Disjoint p.1 p.2 ∧
    (p.1.card = 1 ∨ p.1.card = 2) ∧ p.2.card ≤ 2 * p.1.card) &&
  test k (change w p.1 p.2)

def step (l : List I) (test : ℕ → (I → ℕ) → Bool) (k : ℕ) (w : I → ℕ) : I → ℕ :=
  match (trials l).find? (legal test k w) with
  | none => w
  | some (D,P) => change w D P

variable [Fintype V] [DecidableEq V] {G : I → Sym2 V}
    {l : List I} {test : ℕ → (I → ℕ) → Bool} {k : ℕ}

theorem legal_iff (ht : ∀ w, test k w = true ↔ Safe G w k) (w : I → ℕ) (D P : Finset I) :
    legal test k w (D,P) = true ↔ Move G w k D P := by
  simp only [legal,Bool.and_eq_true,decide_eq_true_eq,ht]
  exact ⟨fun ⟨⟨a,b,c,d,e⟩,f⟩ => ⟨a,b,c,d,e,f⟩,
    fun m => ⟨⟨m.down,m.up,m.disjoint,m.size,m.cost⟩,m.safe⟩⟩

theorem step_correct (hl : ∀ i, i ∈ l) (ht : ∀ w, test k w = true ↔ Safe G w k)
    (hk : 4 ∣ k) (w : I → ℕ) (hs : Safe G w k) :
    if candidates w = ∅ then step l test k w = w
    else ∃ D P, Move G w k D P ∧ step l test k w = change w D P := by
  unfold step
  cases h : (trials l).find? (legal test k w) with
  | none =>
    split
    · rfl
    next hc =>
      obtain ⟨D,P,m⟩ := move_exists hs hk (nonempty_of_ne_empty hc)
      have hd := m.size
      have hp := m.cost
      have hm : (D,P) ∈ trials l := List.mem_product.mpr ⟨choices_complete hl 2 D (by omega),
        choices_complete hl 4 P (by omega)⟩
      exact (List.find?_eq_none.mp h _ hm ((legal_iff ht w D P).mpr m)).elim
  | some p =>
    obtain ⟨D,P⟩ := p
    have m := (legal_iff ht w D P).mp (List.find?_some h)
    split
    next hc =>
      have hn := card_le_card m.down
      rw [hc,card_empty] at hn
      have := m.size
      omega
    · exact ⟨D,P,m,rfl⟩

theorem pass_correct (hl : ∀ i, i ∈ l) (ht : ∀ w, test k w = true ↔ Safe G w k)
    (hk : 4 ∣ k) {w : I → ℕ} (hs : Safe G w k) (n : ℕ) (hn : (candidates w).card ≤ n) :
    Finished G w ((step l test k)^[n] w) k := by
  induction n generalizing w with
  | zero => exact Finished.refl hs (card_eq_zero.mp (Nat.eq_zero_of_le_zero hn))
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    have hm := step_correct hl ht hk w hs
    split at hm
    next hc =>
      rw [hm]
      exact ih hs (by simp [hc])
    next =>
      obtain ⟨D,P,m,h⟩ := hm
      rw [h]
      have hle := m.decrease
      exact Finished.prepend m (ih m.safe (by omega))

end MAP.UniformRuns

namespace MAP.UniformRuns

open Finset MAP.EvenCuts

variable {V F E : Type} [Fintype F] [Fintype E] [DecidableEq F] [DecidableEq E]

/-- At scale four, raise all threes if ones outnumber threes on paid labels. -/
def prepare (w : F ⊕ E → ℕ) : F ⊕ E → ℕ :=
  if (univ.filter (fun e => w (.inr e) = 3)).card <
     (univ.filter (fun e => w (.inr e) = 1)).card then
    fun i => if w i = 3 then 4 else w i
  else w

omit [Fintype F] [DecidableEq F] [DecidableEq E] in
theorem prepare_weight (x : E → ℝ) (hi : Quarter.QuarterIntegral x) :
    prepare (Quarter.weight (F := F) x) = Quarter.weight (Quarter.preprocess x) := by
  have hh : univ.filter (fun e => Quarter.weight (F := F) x (.inr e) = 3) =
      Quarter.highs x := by
    ext e
    rcases hi e with h|h|h|h|h <;> norm_num [Quarter.weight,h]
  have hl : univ.filter (fun e => Quarter.weight (F := F) x (.inr e) = 1) =
      Quarter.lows x := by
    ext e
    rcases hi e with h|h|h|h|h <;> norm_num [Quarter.weight,h]
  rw [prepare,hh,hl,Quarter.preprocess]
  split
  · funext i
    cases i with
    | inl f => rfl
    | inr e =>
      rcases hi e with h|h|h|h|h <;> norm_num [Quarter.weight,Quarter.raiseHigh,h]
  · rfl

/-- Capacities are doubled. A paid label is bought if it reaches two. -/
def runHalf (l : List (F ⊕ E)) (test : ℕ → (F ⊕ E → ℕ) → Bool) (q : ℕ)
    (w : F ⊕ E → ℕ) : Finset E :=
  let z := (step l test (2 * q))^[Fintype.card E] w
  univ.filter (fun e => 2 ≤ z (.inr e))

/-- The two passes use thresholds 4q and 2q, with integer division between passes. -/
def runQuarter (l : List (F ⊕ E)) (test : ℕ → (F ⊕ E → ℕ) → Bool) (q : ℕ)
    (w : F ⊕ E → ℕ) : Finset E :=
  let z := (step l test (4 * q))^[Fintype.card E] (prepare w)
  runHalf l test q (fun i => z i / 2)

variable [Fintype V] [DecidableEq V] (G : Network V F E)
    {l : List (F ⊕ E)} {test : ℕ → (F ⊕ E → ℕ) → Bool} {q : ℕ}

theorem runHalf_correct (hl : ∀ i, i ∈ l)
    (ht : ∀ k w, test k w = true ↔ Safe (Half.ends G) w k) (hq : 2 ∣ q)
    (x : E → ℝ) (hx : G.UniformLP q x) (hh : Half.HalfIntegral x) :
    let Q := runHalf l test q (Half.weight x)
    G.UniformFeasible q Q ∧ (∀ e ∈ Q, 0 < x e) ∧
      Q.card ≤ (Half.ones x).card + 2 * (Half.halves x).card / 3 ∧
      3 * (Q.card : ℝ) ≤ 4 * (∑ e, x e) - (Half.ones x).card := by
  obtain ⟨D,P,hd,hu,hc,hs,hz⟩ :=
    pass_correct hl (ht (2*q)) (by omega) (Half.uniform_safe G x hx hh)
      (Fintype.card E) (by rw [Half.candidates_card]; exact card_le_univ _)
  have he : runHalf l test q (Half.weight x) = Half.purchase x D P := by
    simp only [runHalf,hz,Half.purchase]
  dsimp only
  rw [he]
  have hb := Half.purchase_bound x hd hu hc
  refine ⟨?_,?_,hb,Half.real_bound x hh hb⟩
  · intro S hS
    have h := hs S hS
    rw [hz,Half.cap_purchase G x hd hu] at h
    omega
  · intro e he
    rcases (Half.mem_purchase x hd hu).mp he with he'|he'
    · rw [(Half.mem_ones x).mp he']
      norm_num
    · have h : Sum.inr e ∈ candidates (Half.weight (F := F) x) :=
        hu ▸ mem_union_right D he'
      rw [(Half.paid_candidate x e).mp h]
      norm_num

/-- Correctness of the entire quarter-integral routine for even demand.
The output uses only positive coordinates and meets the sharpened price bound. -/
theorem runQuarter_correct (hl : ∀ i, i ∈ l)
    (ht : ∀ k w, test k w = true ↔ Safe (Half.ends G) w k) (hq : 2 ∣ q)
    (x : E → ℝ) (hx : G.UniformLP q x) (hi : Quarter.QuarterIntegral x) :
    let Q := runQuarter l test q (Quarter.weight x)
    G.UniformFeasible q Q ∧ (∀ e ∈ Q, 0 < x e) ∧ (Q.card : ℝ) ≤ Quarter.sharperPrice x := by
  let y := Quarter.preprocess x
  have hy := Quarter.uniform_preprocess_feasible G x hx
  have hi' := Quarter.preprocess_integral x hi
  let z := (step l test (4*q))^[Fintype.card E] (Quarter.weight y)
  have hf : Finished (Half.ends G) (Quarter.weight y) z (4*q) :=
    pass_correct hl (ht (4*q)) (dvd_mul_right 4 q) (Quarter.uniform_safe G y hy hi')
      (Fintype.card E) (by rw [Quarter.candidates_weight y hi',card_map]; exact card_le_univ _)
  obtain ⟨hh,hz,hd⟩ := Quarter.uniform_finished_half G y hi' hf
  have hw : (fun i => z i / 2) = Half.weight (F := F) (Quarter.decode z) := by
    funext i
    rw [hd]
    omega
  have he : runQuarter l test q (Quarter.weight x) =
      runHalf l test q (Half.weight (Quarter.decode z)) := by
    rw [runQuarter,prepare_weight x hi,← hw]
  dsimp only
  rw [he,← Quarter.price_preprocess x]
  obtain ⟨hQ,hpos,_,hc⟩ := runHalf_correct G hl ht hq _ hz hh
  refine ⟨hQ,?_,(Quarter.uniform_finished_correct G y hi' hf hh
    (fun e => hd (.inr e))).2 _ hc⟩
  intro e he'
  have h := hpos e he'
  by_contra hn
  have hx0 := le_antisymm (le_of_not_gt hn) (hx.1 e).1
  have hy0 : y e = 0 := by
    unfold y Quarter.preprocess
    split <;> norm_num [Quarter.raiseHigh,hx0]
  obtain ⟨D,P,_,hu,_,_,hz'⟩ := hf
  rw [hz',Quarter.decode_change y hi' hu,hy0] at h
  norm_num at h

end MAP.UniformRuns
