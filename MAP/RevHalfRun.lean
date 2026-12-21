/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.RevHalfMove
public import MAP.UniformRuns
public import MAP.RoundRun

/-!
# Bounded search using the pairing argument

The sectors and pairs are only needed for existence. The algorithm
tries subsets of at most two deletions and four promotions, using a
cut oracle. We apply the resulting bound at scales two and four.
-/

@[expose] public section
namespace MAP.EvenCuts.RevHalf

open Finset MAP.UniformRuns

variable {V F E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Every step has a list of exactly the indicated length. Iterating
at least as many steps as there are candidates completes the rounding. -/
theorem bounded_round {G : E → Sym2 V} {w : E → ℕ} {k : ℕ} {l : List E}
    {test : ℕ → (E → ℕ) → Bool} (hl : ∀ i, i ∈ l)
    (ht : ∀ z, test k z = true ↔ Safe G z k)
    (hk : 4 ∣ k) (hs : Safe G w k) (n : ℕ) (hn : (candidates w).card ≤ n) :
    (trials l).length = (l.length + 1) ^ 6 ∧ Finished G w ((step l test k)^[n] w) k := by
  refine ⟨trials_length _,(finish_iterate G k (step l test k) id (fun _ => True)
    ?_ w n trivial hs hn).2⟩
  intro z _ hz
  refine ⟨trivial,?_⟩
  change Safe G z k at hz
  simp only [id_eq,step]
  cases h : (trials l).find? (legal test k z) with
  | none =>
    split
    · rfl
    next hc =>
      obtain ⟨D,U,m⟩ := move_exists hz hk (nonempty_of_ne_empty hc)
      have hd := m.size
      have hu := m.cost
      have hm : (D,U) ∈ trials l := List.mem_product.mpr
        ⟨choices_complete hl 2 D (by omega),choices_complete hl 4 U (by omega)⟩
      exact (List.find?_eq_none.mp h _ hm ((legal_iff ht z D U).mpr m)).elim
  | some p =>
    obtain ⟨D,U⟩ := p
    have m := (legal_iff ht z D U).mp (List.find?_some h)
    split
    next hc =>
      have hn := card_le_card m.down
      rw [hc,card_empty] at hn
      have := m.size
      omega
    · exact ⟨D,U,m,rfl⟩

variable [Fintype F] [DecidableEq F] (G : Network V F E)
    {l : List (F ⊕ E)} {test : ℕ → (F ⊕ E → ℕ) → Bool} {q : ℕ}

/-- Only half-links can change. Dividing by two gives the integral
cut and cost bounds for every even demand, including demand two. -/
theorem half_bound (hl : ∀ i, i ∈ l)
    (ht : ∀ k z, test k z = true ↔ Safe (Half.ends G) z k) (hq : 2 ∣ q)
    (x : E → ℝ) (hx : G.UniformLP q x) (hh : Half.HalfIntegral x) :
    let Q := runHalf l test q (Half.weight x)
    G.UniformFeasible q Q ∧ Half.ones x ⊆ Q ∧ Q ⊆ Half.ones x ∪ Half.halves x ∧
      Q.card ≤ (Half.ones x).card + 2 * (Half.halves x).card / 3 ∧
      3 * (Q.card : ℝ) ≤ 4 * (∑ e, x e) - (Half.ones x).card := by
  obtain ⟨D,U,hd,hu,hc,hs,hz⟩ :=
    (bounded_round hl (ht (2*q)) (by omega) (Half.uniform_safe G x hx hh)
      (Fintype.card E) (by rw [Half.candidates_card]; exact card_le_univ _)).2
  have he : runHalf l test q (Half.weight x) = Half.purchase x D U := by
    simp only [runHalf,hz,Half.purchase]
  dsimp only
  rw [he]
  have hb := Half.purchase_bound x hd hu hc
  refine ⟨?_,fun e h => (Half.mem_purchase x hd hu).mpr (.inl h),?_,hb,Half.real_bound x hh hb⟩
  · intro S hS
    have h := hs S hS
    rw [hz,Half.cap_purchase G x hd hu] at h
    omega
  intro e h
  rcases (Half.mem_purchase x hd hu).mp h with h | h
  · exact mem_union_left _ h
  apply mem_union_right
  rw [Half.mem_halves,← Half.paid_candidate (F := F),← hu]
  exact mem_union_right D h

/-- Preprocess the three-quarter entries and use the same search at
both scales to obtain the minimum of the two price expressions. -/
theorem quarter_bound (hl : ∀ i, i ∈ l)
    (ht : ∀ k z, test k z = true ↔ Safe (Half.ends G) z k) (hq : 2 ∣ q)
    (x : E → ℝ) (hx : G.UniformLP q x) (hi : Quarter.QuarterIntegral x) :
    let Q := runQuarter l test q (Quarter.weight x)
    G.UniformFeasible q Q ∧ (Q.card : ℝ) ≤ Quarter.sharperPrice x := by
  let y := Quarter.preprocess x
  have hy := Quarter.uniform_preprocess_feasible G x hx
  have hyi := Quarter.preprocess_integral x hi
  let z := (step l test (4*q))^[Fintype.card E] (Quarter.weight y)
  have hf : Finished (Half.ends G) (Quarter.weight y) z (4*q) :=
    (bounded_round hl (ht (4*q)) (dvd_mul_right 4 q) (Quarter.uniform_safe G y hy hyi)
      (Fintype.card E) (by rw [Quarter.candidates_weight y hyi,card_map]; exact card_le_univ _)).2
  obtain ⟨hh,hz,hd⟩ := Quarter.uniform_finished_half G y hyi hf
  have hw : (fun i => z i / 2) = Half.weight (F := F) (Quarter.decode z) := by
    funext i
    rw [hd]
    omega
  have he : runQuarter l test q (Quarter.weight x) =
      runHalf l test q (Half.weight (Quarter.decode z)) := by
    rw [runQuarter,prepare_weight x hi,← hw]
  dsimp only
  rw [he,← Quarter.price_preprocess x]
  obtain ⟨hQ,_,_,_,hc⟩ := half_bound G hl ht hq _ hz hh
  exact ⟨hQ,(Quarter.uniform_finished_correct G y hyi hf hh (fun e => hd (.inr e))).2 _ hc⟩

end MAP.EvenCuts.RevHalf
