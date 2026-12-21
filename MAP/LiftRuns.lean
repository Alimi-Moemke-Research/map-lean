/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.LiftRun
public import MAP.SplitRuns

/-!
# Lifting one whole odd ear through a contraction

Split the list at marked vertices. Lift the runs in order, preserving
freshness for later runs. Charge one new twin for each odd run.
-/

@[expose] public section
namespace MAP.Lift

open Finset MAP.Matching
open Cslib.Combinatorics.HamiltonianAndGallai

variable {U W : Type} {K : SimpleGraph W} {marked : W → Prop}
    {H : SimpleGraph (Index U W)} {S : Finset (Index U W)}
    {a b : W} {L : List W}

private def runCost (runs : List (List W)) : ℕ :=
  runs.flatten.length + runs.countP (fun l => l.length % 2 == 1)

private theorem runCost_cons (l : List W) (runs : List (List W)) :
    runCost (l :: runs) = l.length + l.length % 2 + runCost runs := by
  simp only [runCost, List.flatten_cons, List.length_append, List.countP_cons, beq_iff_eq]
  split <;> omega

variable [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W] [DecidableRel H.Adj]

/-- Every unfinished suffix begins at a marked vertex. Consequently the last
run can still be padded even when the suffix has an odd number of vertices. -/
private theorem lift_runs [DecidablePred marked] (sp : Space K marked H)
    (hS : IsFactorCritical (H.induce (S : Set (Index U W))))
    (hi : ∀ u, inner u ∈ S)
    (ha : outer a ∈ S ∨ marked a) (hb : outer b ∈ S ∨ marked b)
    (hp : (a :: (L ++ [b])).IsChain K.Adj)
    (ho : ¬ Even L.length → marked a ∨ marked b)
    (hf : ∀ w ∈ L, Fresh S w) (hn : L.Nodup) :
    ∃ T : Finset (Index U W), IsFactorCritical (H.induce (T : Set (Index U W))) ∧
      S ⊆ T ∧ (∀ w ∈ L, ¬ marked w → outer w ∈ T) ∧
      (∀ w ∉ L, Fresh S w → Fresh T w) ∧
      T.card ≤ S.card + runCost (L.splitOnP fun w => decide (marked w)) := by
  induction L using split_induction (fun w => decide (marked w)) generalizing S a with
  | single l hl =>
    have hu : ∀ w ∈ l, ¬ marked w := by simpa using hl
    obtain ⟨T,hT,hST,hout,hnew,hc⟩ := lift_run sp hS hi ha hb hp ho hu hf hn
    refine ⟨T,hT,hST,fun w hw _ => hout w hw,hnew,?_⟩
    rw [List.splitOnP_eq_singleton hl, runCost_cons]
    have hz : runCost ([] : List (List W)) = 0 := rfl
    omega
  | more l x t hl hx ih =>
    have hu : ∀ w ∈ l, ¬ marked w := by simpa using hl
    have hm : marked x := of_decide_eq_true hx
    obtain ⟨hnl,hnt,hd⟩ := List.nodup_append.mp hn
    have hleft : ((a :: (l ++ [x])) ++ (t ++ [b])).IsChain K.Adj := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using hp
    have hright : ((a :: l) ++ (x :: (t ++ [b]))).IsChain K.Adj := by
      simpa only [List.append_assoc, List.cons_append] using hp
    obtain ⟨R,hR,hSR,hlout,hlfresh,hlc⟩ :=
      lift_run sp hS hi ha (Or.inr hm) hleft.left_of_append
        (fun _ => Or.inr hm) hu (fun w hw => hf w (List.mem_append_left _ hw)) hnl
    have fresh_tail : ∀ w ∈ t, Fresh R w := by
      intro w hw
      have hw' := List.mem_cons_of_mem x hw
      exact hlfresh w (fun h => hd w h w hw' rfl) (hf w (List.mem_append_right _ hw'))
    obtain ⟨T,hT,hRT,htout,htfresh,htc⟩ :=
      ih hR (fun u => hSR (hi u)) (Or.inr hm) (hb.imp_left fun h => hSR h)
        hright.right_of_append (fun _ => Or.inl hm) fresh_tail (List.nodup_cons.mp hnt).2
    refine ⟨T,hT,hSR.trans hRT,?_,?_,?_⟩
    · intro w hw hwm
      rcases List.mem_append.mp hw with hw | hw
      · exact hRT (hlout w hw)
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact False.elim (hwm hm)
        · exact htout w hw hwm
    · intro w hw hfw
      exact htfresh w (fun h => hw (List.mem_append_right _ (List.mem_cons_of_mem _ h)))
        (hlfresh w (fun h => hw (List.mem_append_left _ h)) hfw)
    · rw [List.splitOnP_append_cons_of_forall_mem hl x hx, runCost_cons]
      omega

/-- Lemma 5.1 for one ear. Each marked internal vertex pays for at most
one padding twin, so the number of inserted vertices is at most the length
of the original internal list. -/
theorem lift_ear (sp : Space K marked H)
    (hS : IsFactorCritical (H.induce (S : Set (Index U W))))
    (hi : ∀ u, inner u ∈ S)
    (ha : outer a ∈ S ∨ marked a) (hb : outer b ∈ S ∨ marked b)
    (hp : (a :: (L ++ [b])).IsChain K.Adj)
    (he : Even L.length) (hf : ∀ w ∈ L, Fresh S w) (hn : L.Nodup) :
    ∃ T : Finset (Index U W), IsFactorCritical (H.induce (T : Set (Index U W))) ∧
      S ⊆ T ∧ (∀ w ∈ L, ¬ marked w → outer w ∈ T) ∧
      (∀ w ∉ L, Fresh S w → Fresh T w) ∧ T.card ≤ S.card + L.length := by
  classical
  obtain ⟨T,hT,hST,hout,hnew,hc⟩ :=
    lift_runs sp hS hi ha hb hp (fun h => (h he).elim) hf hn
  refine ⟨T,hT,hST,hout,hnew,hc.trans (Nat.add_le_add_left ?_ _)⟩
  let p := fun w => decide (marked w)
  exact (Nat.add_le_add_left (split_runs_budget p he) _).trans_eq (split_runs_accounting p L)

end MAP.Lift
