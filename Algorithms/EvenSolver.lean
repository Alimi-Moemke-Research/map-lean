/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WeightUpdate
public import MinCut
public import MAP.EvenRounding
public import MAP.RevHalfMove
public import MAP.RoundRun
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-!
# Lemma 8.1. Rounding with a binary threshold

The input gives the vertices, a labelled edge table, a list of capacities
indexed by edge keys, and the threshold. During the search the original
capacities stay fixed. Two sublists record the accumulated changes.
-/

@[expose] public section
namespace MAP.Backend.WCut

open Finset MAP.EvenCuts Cslib.Complexity Turing.MultiTapeTM

abbrev Job := ((List ℕ × Table) × Weights) × ℕ
abbrev encJob := encProd (encProd (encProd encNames encTable) encWeights) encNat

variable (j : Job) (s : HalfState)

def checkMove (r : HalfState) : Bool :=
  let t := j.1.1.2
  testCut (asGraph j.1.1.1 t (updated t j.1.2 (extend t s r))) j.2

def successful : List HalfState :=
  (trials (oddKeys j.1.1.2 j.1.2 s)).filter (checkMove j s)

def firstMove : HalfState := (successful j s).headD ([],[])

def step : HalfState := extend j.1.1.2 s (firstMove j s)

def run : HalfState := (step j)^[j.1.1.2.length] ([],[])

def roundWeights : Weights := updated j.1.1.2 j.1.2 (run j)

set_option maxHeartbeats 1500000 in
@[fun_prop] theorem checkMove_polytime :
    ComputableInPolyTime (fun x : (Job × HalfState) × HalfState =>
      checkMove x.1.1 x.1.2 x.2)
      (encProd (encProd encJob encHalfState) encHalfState) encBool := by
  have p := ComputableInPolyTime.fst (encProd encJob encHalfState) encHalfState
  have r := ComputableInPolyTime.snd (encProd encJob encHalfState) encHalfState
  have j := p.fst'
  have tab := j.fst'.fst'.snd'
  have z := extend_polytime.comp ((tab.prod p.snd').prod r)
  have w := updated_polytime.comp ((tab.prod j.fst'.snd').prod z)
  have g := asGraph_polytime.comp (j.fst'.fst'.prod w)
  exact testCut_polytime.comp (g.prod j.snd')

@[fun_prop] theorem firstMove_polytime :
    ComputableInPolyTime (fun x : Job × HalfState => firstMove x.1 x.2)
      (encProd encJob encHalfState) encHalfState := by
  have xs : ComputableInPolyTime (fun x : Job × HalfState =>
      trials (oddKeys x.1.1.1.2 x.1.1.2 x.2))
      (encProd encJob encHalfState) (encList encHalfState) := by
    have j := ComputableInPolyTime.fst encJob encHalfState
    have s := ComputableInPolyTime.snd encJob encHalfState
    exact trials_polytime.comp (oddKeys_polytime.comp
      ((j.fst'.fst'.snd'.prod j.fst'.snd').prod s))
  have hf := ComputableInPolyTime.filterWithInput (encA := encHalfState)
    (test := fun x : Job × HalfState => checkMove x.1 x.2) xs checkMove_polytime
  exact (ComputableInPolyTime.headD (encA := encHalfState) ([],[])).comp hf

@[fun_prop] theorem step_polytime :
    ComputableInPolyTime (fun x : Job × HalfState => step x.1 x.2)
      (encProd encJob encHalfState) encHalfState := by
  have j := ComputableInPolyTime.fst encJob encHalfState
  have s := ComputableInPolyTime.snd encJob encHalfState
  exact extend_polytime.comp ((j.fst'.fst'.snd'.prod s).prod firstMove_polytime)

theorem run_sublist (n : ℕ) :
    let a := (step j)^[n] ([],[])
    a.1.Sublist (j.1.1.2.map Prod.fst) ∧ a.2.Sublist (j.1.1.2.map Prod.fst) := by
  cases n with
  | zero => exact ⟨List.nil_sublist _,List.nil_sublist _⟩
  | succ n =>
    rw [Function.iterate_succ_apply']
    exact extend_sublist _ _ _

@[fun_prop] theorem run_polytime : ComputableInPolyTime run encJob encHalfState := by
  have pi := ComputableInPolyTime.id' (encIn := encJob)
  have keys : ComputableInPolyTime (fun j : Job => j.1.1.2.map Prod.fst)
      encJob encNames := by fun_prop
  have hn := (ComputableInPolyTime.length encRow (encL := encTable)).comp pi.fst'.fst'.snd'
  have bound := (keys.prod keys).polyBounded_length
  refine ComputableInPolyTime.iterateWith (step := step)
    pi hn (ComputableInPolyTime.const ([],[])) step_polytime bound ?_
  intro x n _
  obtain ⟨hl,hr⟩ := run_sublist x n
  simp only [encHalfState,length_encProd]
  exact Nat.add_le_add (Nat.add_le_add_right
    (Nat.mul_le_mul_left 2 (length_encList_sublist encNat hl)) 1)
    (length_encList_sublist encNat hr)

@[fun_prop] theorem roundWeights_polytime :
    ComputableInPolyTime roundWeights encJob encWeights := by
  have j := ComputableInPolyTime.id' (encIn := encJob)
  exact updated_polytime.comp ((j.fst'.fst'.snd'.prod j.fst'.snd').prod run_polytime)

variable (h : ValidTable j.1.1.1 j.1.1.2) (hk : 4 ∣ j.2)

include h in
theorem checkMove_spec (hl : Legal j.1.1.2 j.1.2 s) (r : HalfState)
    (hr : r ∈ trials (oddKeys j.1.1.2 j.1.2 s)) :
    checkMove j s r = true ↔ Safe (endpoints h)
      (change (current j.1.1.2 j.1.2 s) (selection j.1.1.2 r.1) (selection j.1.1.2 r.2)) j.2 := by
  dsimp only [checkMove]
  rw [testCut_spec _ _ (asGraph_wellFormed h _),asGraph_safe h,
    ← current_extend h hl hr]
  have hw (t : Table) (W : Weights) (z : HalfState) :
      (fun e : Entry t => lookupW (updated t W z) e.val.1) = current t W z := by
    funext e
    exact lookupW_updated _ _ _ _
  rw [hw]

include h hk in
theorem step_spec (hl : Legal j.1.1.2 j.1.2 s)
    (hs : Safe (endpoints h) (current j.1.1.2 j.1.2 s) j.2) :
    Legal j.1.1.2 j.1.2 (step j s) ∧
    (if candidates (current j.1.1.2 j.1.2 s) = ∅ then
      current j.1.1.2 j.1.2 (step j s) = current j.1.1.2 j.1.2 s
     else ∃ D U, Move (endpoints h) (current j.1.1.2 j.1.2 s) j.2 D U ∧
      current j.1.1.2 j.1.2 (step j s) = change (current j.1.1.2 j.1.2 s) D U) := by
  by_cases hn : candidates (current j.1.1.2 j.1.2 s) = ∅
  · rw [ite_eq_left hn]
    have he : successful j s = [] := by
      by_contra ne
      obtain ⟨⟨d,p⟩,hm⟩ := List.exists_mem_of_ne_nil _ ne
      obtain ⟨hd,_,_,sz,_⟩ :=
        weight_trials_sound h j.1.2 s (List.mem_filter.mp hm).1
      have hh := card_le_card hd
      rw [hn,card_empty] at hh
      omega
    rw [step,firstMove,he,List.headD_nil]
    exact ⟨hl.extend_nil,current_extend_nil _ _ _⟩
  rw [ite_eq_right hn]
  obtain ⟨D,U,m⟩ := RevHalf.move_exists hs hk (ne_empty_iff_nonempty.mp hn)
  obtain ⟨d,p,hm,rfl,rfl⟩ :=
    weight_trials_complete h j.1.2 s m.down m.up m.disjoint m.size m.cost
  have hne : successful j s ≠ [] :=
    List.ne_nil_of_mem (a := (d,p))
      (List.mem_filter.mpr ⟨hm,(checkMove_spec j s h hl (d,p) hm).mpr m.safe⟩)
  have hc : firstMove j s ∈ successful j s := by
    unfold firstMove
    cases he : successful j s with
    | nil => exact False.elim (hne he)
    | cons => exact List.mem_cons_self
  obtain ⟨hr,ht⟩ := List.mem_filter.mp hc
  have hz := (checkMove_spec j s h hl _ hr).mp ht
  obtain ⟨hd,hp,hdis,hsize,hcost⟩ := weight_trials_sound h j.1.2 s
    (d := (firstMove j s).1) (p := (firstMove j s).2) hr
  exact ⟨hl.extend h hr,_,_,⟨hd,hp,hdis,hsize,hcost,hz⟩,current_extend h hl hr⟩

include h hk in
theorem run_spec (hs : Safe (endpoints h) (fun e => lookupW j.1.2 e.val.1) j.2) :
    Finished (endpoints h) (fun e => lookupW j.1.2 e.val.1)
      (fun e => lookupW (roundWeights j) e.val.1) j.2 := by
  have he : (fun e : Entry j.1.1.2 => lookupW (roundWeights j) e.val.1) =
      current j.1.1.2 j.1.2 (run j) := by
    funext e
    exact lookupW_updated _ _ _ _
  rw [he,← current_nil j.1.1.2 j.1.2]
  rw [← current_nil j.1.1.2 j.1.2] at hs
  have hn : (candidates (current j.1.1.2 j.1.2 ([],[]))).card ≤ j.1.1.2.length := by
    refine (card_le_univ _).trans ?_
    have hc := selection_card h h.1 (fun _ hx => hx)
    rw [selection_all,card_univ,List.length_map] at hc
    exact hc.le
  exact (finish_iterate _ _ (step j) (current j.1.1.2 j.1.2) (Legal j.1.1.2 j.1.2)
    (fun s => step_spec j s h hk) _ _ (Legal.nil _ _) hs hn).2

/-- Lemma 8.1 with the threshold and all capacities given in binary.
The returned list records the new capacity of each label in input order. -/
theorem even_rounding_polytime :
    ComputableInPolyTime roundWeights encJob encWeights ∧
    ∀ (vs : List ℕ) (t : Table) (W : Weights) (k : ℕ) (h : ValidTable vs t),
      4 ∣ k → ∀ w : Entry t → ℕ, (∀ e, lookupW W e.val.1 = w e) →
      Safe (endpoints h) w k →
      let z := roundWeights (((vs,t),W),k)
      z.map Prod.fst = t.map Prod.fst ∧
      Finished (endpoints h) w (fun e => lookupW z e.val.1) k := by
  refine ⟨roundWeights_polytime,?_⟩
  intro vs t W k h hk w hw hs
  have he : (fun e : Entry t => lookupW W e.val.1) = w := funext hw
  subst w
  exact ⟨by simp [roundWeights,updated,Function.comp_def],
    run_spec (((vs,t),W),k) h hk hs⟩

end MAP.Backend.WCut
