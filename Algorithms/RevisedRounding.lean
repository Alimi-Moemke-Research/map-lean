/- SPDX-License-Identifier: Apache-2.0 -/
module

public import HalfSolver
public import EvenSolver
public import QuarterSolver
public import MAP.ExtensionSolvers
public import MAP.RevHalfRun

/-!
# Encoded rounding with the revised move theorem

The searches in HalfLoop and EvenSolver use the pairing argument for
existence of a passing trial. Their running time is measured on the
encoded input, including the binary capacities and threshold. Here we
state the guarantees directly on the returned tables and lists of keys.
-/

@[expose] public section
namespace MAP.Backend.RevisedRounding

open Finset MAP.EvenCuts MAP.Backend.WCut Cslib.Complexity Turing.MultiTapeTM

/-- Even capacities stay fixed and each odd capacity changes by one.
At least a third of the initially odd labels decrease. -/
theorem even_polytime :
    ComputableInPolyTime roundWeights encJob encWeights ∧
    ∀ (vs : List ℕ) (t : Table) (W : Weights) (k : ℕ) (h : ValidTable vs t),
      4 ∣ k → ∀ w : Entry t → ℕ, (∀ e, lookupW W e.val.1 = w e) →
      Safe (endpoints h) w k →
      let out := roundWeights (((vs,t),W),k)
      let z := fun e : Entry t => lookupW out e.val.1
      out.map Prod.fst = t.map Prod.fst ∧ Safe (endpoints h) z k ∧
      (∀ e, Even (z e) ∧ (Even (w e) → z e = w e) ∧
        (Odd (w e) → z e + 1 = w e ∨ z e = w e + 1)) ∧
      (candidates w).card ≤ 3 * ((candidates w).filter fun e => z e + 1 = w e).card := by
  refine ⟨roundWeights_polytime,?_⟩
  intro vs t W k h hk w hw hs
  obtain ⟨hkeys,D,U,_,hu,hb,hcut,hz⟩ := even_rounding_polytime.2 vs t W k h hk w hw hs
  dsimp only
  refine ⟨hkeys,hcut,?_,?_⟩
  · intro e
    have hc : e ∈ D ∨ e ∈ U ↔ w e % 2 = 1 := by rw [← mem_union,hu,mem_candidates]
    have he := congrFun hz e
    dsimp only [change] at he
    rw [Nat.even_iff,Nat.even_iff,Nat.odd_iff]
    split_ifs at he with hd hp
    · have := hc.mp (.inl hd)
      omega
    · have := hc.mp (.inr hp)
      omega
    · have hn := mt hc.mpr (not_or.mpr ⟨hd,hp⟩)
      omega
  apply hb.trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro e he
  have hc : e ∈ candidates w := hu ▸ mem_union_left U he
  refine mem_filter.mpr ⟨hc,?_⟩
  have hdown := congrFun hz e
  simp only [change,he,ite_true] at hdown
  rw [mem_candidates] at hc
  omega

/-- The half-integral solver keeps every input one and buys only
positive links. The integer bound counts the actual output keys. -/
theorem half_polytime :
    ComputableInPolyTime roundHalf encRoundingInput encNames ∧
    ∀ (I : Input) (h : Valid I) (O H : List ℕ) (x : Entry I.2.2 → ℝ),
      (network I h).LPFeasible x → Half.HalfIntegral x →
      selection I.2.2 O = Half.ones x → selection I.2.2 H = Half.halves x →
      let ys := roundHalf (I,O,H)
      let Q := selection I.2.2 ys
      ys.Nodup ∧ (∀ i ∈ ys, i ∈ I.2.2.map Prod.fst) ∧
      (network I h).Feasible Q ∧ Half.ones x ⊆ Q ∧ Q ⊆ Half.ones x ∪ Half.halves x ∧
      ys.length ≤ (Half.ones x).card + 2 * (Half.halves x).card / 3 ∧
      3 * (ys.length : ℝ) ≤ 4 * (∑ e, x e) - (Half.ones x).card := by
  refine ⟨roundHalf_polytime,?_⟩
  intro I h O H x hfeas hx ho hh
  have hc := selections_disjoint I O H x ho hh
  have hs := scaledWeight_safe I O H x ho hh h hx hfeas
  have ht : CheckSpec scaledTest := fun I O H h hd => scaledTest_spec I O H h hd
  have hf := halfRun_spec scaledTest I (O,H) h ht hc hs
  have he : stateWeight I (O,H) = Half.weight x := scaledWeight_eq I O H x ho hh hx
  rw [he] at hf
  let ys := roundHalf (I,O,H)
  let rest := (halfRun scaledTest I (O,H)).2
  obtain ⟨hQ,hb,hr⟩ := finished_correct I ys rest x h hx hf
  have sub := roundHalf_sublist I O H
  have hn := h.2.1.sublist sub
  have hk : ∀ i ∈ ys, i ∈ I.2.2.map Prod.fst := fun _ hi => sub.subset hi
  rw [selection_card h.2 hn hk] at hb hr
  obtain ⟨D,U,hd,hu,_,_,hz⟩ := hf
  have hmem (e : Entry I.2.2) : e ∈ selection I.2.2 ys ↔ e ∈ Half.ones x ∨ Sum.inr e ∈ U := by
    rw [mem_scaled_ones I ys rest,← Half.mem_purchase x hd hu,Half.purchase_iff]
    exact iff_of_eq (congrArg (fun z => 2 ≤ z) (congrFun hz (.inr e)))
  refine ⟨hn,hk,hQ,fun e h => (hmem e).mpr (.inl h),?_,hb,hr⟩
  intro e h
  rcases (hmem e).mp h with h | h
  · exact mem_union_left _ h
  apply mem_union_right
  rw [Half.mem_halves,← Half.paid_candidate (F := Entry I.2.1),← hu]
  exact mem_union_right D h

/-- Apply the existing preprocessing pass to the paid weights before
running the fixed-demand quarter solver. -/
def roundQuarterSharp (d : QuarterInput) : List ℕ :=
  roundQuarter (d.1,preprocessWeights d)

/-- Preprocessing attains the sharper bound on the original input.
The two searches use thresholds eight and four, respectively. -/
theorem quarter_polytime :
    ComputableInPolyTime roundQuarterSharp encQuarterInput encNames ∧
    ∀ (I : Input) (h : Valid I) (W : Weights) (x : Entry I.2.2 → ℝ),
      (network I h).LPFeasible x → Quarter.QuarterIntegral x →
      (∀ e : Entry I.2.2, lookupW W e.val.1 =
        Quarter.weight (F := Entry I.2.1) x (.inr e)) →
      let ys := roundQuarterSharp (I,W)
      ys.Nodup ∧ (∀ i ∈ ys, i ∈ I.2.2.map Prod.fst) ∧
      (network I h).Feasible (selection I.2.2 ys) ∧
      (ys.length : ℝ) ≤ Quarter.sharperPrice x := by
  refine ⟨roundQuarter_polytime.comp
    ((ComputableInPolyTime.fst encInput encWeights).prod preprocessWeights_polytime),?_⟩
  intro I h W x hx hi hw
  rw [← Quarter.price_preprocess x]
  exact quarter_integral_polytime.2 I h _ (Quarter.preprocess x)
    (Quarter.preprocess_feasible _ x hx) (Quarter.preprocess_integral x hi)
    (preprocessWeights_spec I h W x hi hw)

end MAP.Backend.RevisedRounding
