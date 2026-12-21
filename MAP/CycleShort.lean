/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.CycleJoin
public import MAP.CycleJoinReduction
public import MAP.CycleOmitted
public import MAP.CyclePacking
public import MAP.CycleSums
public import MAP.CycleBuyBound

/-!
# Short alternating cycles in a perfect matching instance

Reduce inside the given support before choosing the join. Active
components with zero surplus give vertex-disjoint alternating cycles
of the original support. Every other component omits at least one free
label and contributes no loss in the comparison.
-/

@[expose] public section
noncomputable section
namespace MAP.CycleJoin

open Finset Cslib.Multigraph

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq F] [DecidableEq E] (G : Network V F E)
    (x : E → ℝ)

omit [DecidableEq F] in
theorem perfect_instance (hp : ∀ v, (incidence G.free v).card = 1)
    (hn : 2 ≤ Fintype.card F) (hx : G.LPFeasible x) : G.IsInstance := by
  refine ⟨by rw [perfect_card G hp]; omega,fun v => (hp v).le,?_⟩
  intro S hs
  have hh := G.support_feasible hx S hs
  rw [inter_univ]
  exact hh.trans (Nat.add_le_add_left (card_le_card inter_subset_left) _)

omit [DecidableEq F] [DecidableEq E] [Fintype V] in
private theorem external_mono (z : E → ℝ) (h : ∀ e, 0 < z e → 0 < x e) :
    external G z ⊆ external G x := by
  intro e he
  obtain ⟨hp,hn⟩ := (mem_external G z).mp he
  exact (mem_external G x).mpr ⟨h e hp,hn⟩

set_option maxHeartbeats 1200000

/-- The packing estimate for cycles on two to six pairs. -/
theorem six_bound (hp : ∀ v, (incidence G.free v).card = 1)
    (hn : 2 ≤ Fintype.card F) (hx : G.LPFeasible x) :
    ∃ Q, G.Feasible Q ∧
      (Q.card : ℝ) ≤ 3 / 2 * (∑ e, x e) - ((Fintype.card F : ℝ) + 7) / 63 +
        8 / 7 * ((∑ e, x e) - Fintype.card F) + 29 / 63 * packing G x 6 := by
  obtain ⟨z,hz,hb,hsub,hle,_,hr⟩ := reduce G x hp hn hx
  obtain ⟨J,hj,hs,_,ht,_,hc⟩ := six G z hp hz hb
  have hi := perfect_instance G x hp hn hx
  have hz0 := fun e => (hz e).1
  obtain ⟨Q,hq,hcost⟩ := buy_bound G z J hi hp hz0 hb hj (active G J)
  refine ⟨Q,hq,?_⟩
  apply CycleSavings.short_bound z (external G z) (active G J)
    (fun i => paid G J (vertices G J i)) (fun i => omitted G J (vertices G J i))
    (fun i => surplus G J (vertices G J i)) _ _ _ _ _ ?_ ?_ ?_ ?_ ?_
    hr (external_mass G z hp hz0 hb hn) ?_ hcost hle ?_
  · exact fun _ _ _ he => hs (mem_inside.mp he).1
  · exact fun _ _ _ _ h => paid_disjoint G J h
  · exact fun i _ => (piece G J i).paid_count G J _ hp hj
  · exact fun i hi => (piece G J i).omitted_pos G J _ hp hj ht (mem_filter.mp hi).2
  · exact fun i hi hd => (alternating G J _ z hp hj hs (piece G J i) (mem_filter.mp hi).2 hd).2.2
  · exact (sum_charge_six G J z hp hj).trans_le hc
  · exact from_join G x 6 J hp hj (hs.trans (external_mono G x z hsub))

/-- The packing estimate for cycles on two to eight pairs. -/
theorem eight_bound (hp : ∀ v, (incidence G.free v).card = 1)
    (hn : 2 ≤ Fintype.card F) (hx : G.LPFeasible x) :
    ∃ Q, G.Feasible Q ∧
      (Q.card : ℝ) ≤ 3 / 2 * (∑ e, x e) - ((Fintype.card F : ℝ) + 3) / 27 +
        32 / 27 * ((∑ e, x e) - Fintype.card F) + 5 / 9 * packing G x 8 := by
  obtain ⟨z,hz,hb,hsub,hle,_,hr⟩ := reduce G x hp hn hx
  obtain ⟨J,hj,hs,_,ht,_,hc⟩ := eight G z hp hz hb
  have hi := perfect_instance G x hp hn hx
  have hz0 := fun e => (hz e).1
  obtain ⟨Q,hq,hcost⟩ := buy_bound G z J hi hp hz0 hb hj (active G J)
  refine ⟨Q,hq,?_⟩
  apply EightPairs.short_bound z (external G z) (active G J)
    (fun i => paid G J (vertices G J i)) (fun i => omitted G J (vertices G J i))
    (fun i => surplus G J (vertices G J i)) _ _ _ _ _ ?_ ?_ ?_ ?_ ?_
    hr (external_mass G z hp hz0 hb hn) ?_ hcost hle ?_
  · exact fun _ _ _ he => hs (mem_inside.mp he).1
  · exact fun _ _ _ _ h => paid_disjoint G J h
  · exact fun i _ => (piece G J i).paid_count G J _ hp hj
  · exact fun i hi => (piece G J i).omitted_pos G J _ hp hj ht (mem_filter.mp hi).2
  · exact fun i hi hd => (alternating G J _ z hp hj hs (piece G J i) (mem_filter.mp hi).2 hd).2.2
  · exact (sum_charge_eight G J z hp hj).trans_le hc
  · exact from_join G x 8 J hp hj (hs.trans (external_mono G x z hsub))

end MAP.CycleJoin
