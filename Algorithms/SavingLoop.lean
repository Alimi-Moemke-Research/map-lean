/- SPDX-License-Identifier: Apache-2.0 -/
module

public import SavingPlan
public import SavingTerminal
public import SavingLift
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-!
# Appendix B. Iterating cycle purchases and contractions

The root and the weight table are fixed throughout the loop. Each
contraction preserves the order of the surviving keys. Thus each
purchase occupies at most one copy of the initial paid-key list, and
the input part of the state never increases in encoded length.
-/

@[expose] public section
namespace MAP.Backend.Saving

open Turing.MultiTapeTM

abbrev Data := WCut.Weights × ℕ
abbrev State := Input × List ℕ
abbrev encData := encProd WCut.encWeights encNat
abbrev encState := encProd encInput encNames

variable (b : Data)

def advance (s : State) : State :=
  if done s.1 b.2 then s else
    let z := action s.1 [b.2] b.1
    (collapse s.1 z.1,s.2 ++ listedKeys s.1.2.2 z.2)

def finish (s : State) : List ℕ := s.2 ++ terminal s.1 b.2

def loop (I : Input) (n : ℕ) : List ℕ := finish b ((advance b)^[n] (I,[]))

@[fun_prop] theorem advance_time :
    ComputableInPolyTime (fun z : Data × State => advance z.1 z.2)
      (encProd encData encState) encState := by
  have hb := ComputableInPolyTime.fst encData encState
  have hs := ComputableInPolyTime.snd encData encState
  have hd := done_polytime.comp (hs.fst'.prod hb.snd')
  have hr := ComputableInPolyTime.cons' hb.snd' (ComputableInPolyTime.const [])
  have hz := action_time.comp ((hs.fst'.prod hr).prod hb.fst')
  have hc := collapse_polytime.comp (hs.fst'.prod hz.fst')
  have hk := listedKeys_polytime.comp (hs.fst'.snd'.snd'.prod hz.snd')
  have hp := (ComputableInPolyTime.listAppend encNat).comp (hs.snd'.prod hk)
  exact hd.ite hs (hc.prod hp)

@[fun_prop] theorem finish_time :
    ComputableInPolyTime (fun z : Data × State => finish z.1 z.2)
      (encProd encData encState) encNames := by
  have hb := ComputableInPolyTime.fst encData encState
  have hs := ComputableInPolyTime.snd encData encState
  have ht := terminal_polytime.comp (hs.fst'.prod hb.snd')
  exact (ComputableInPolyTime.listAppend encNat).comp (hs.snd'.prod ht)

variable (I : Input) (n : ℕ)

theorem loop_done (h : done I b.2 = true) : loop b I n = terminal I b.2 := by
  have hs : advance b (I,[]) = (I,[]) := by simp [advance,h]
  rw [loop,Function.iterate_fixed hs]
  rfl

private theorem prefix_finish (xs : List ℕ) :
    finish b ((advance b)^[n] (I,xs)) = xs ++ loop b I n := by
  induction n generalizing I xs with
  | zero => rfl
  | succ n ih =>
    by_cases h : done I b.2 = true
    · have hs : advance b (I,xs) = (I,xs) := by simp [advance,h]
      rw [Function.iterate_fixed hs,loop_done b I _ h]
      rfl
    · rw [loop,Function.iterate_succ_apply,Function.iterate_succ_apply]
      simp only [advance,ite_eq_right h,List.nil_append]
      rw [ih,ih,List.append_assoc]

theorem loop_next (h : done I b.2 ≠ true) :
    let z := action I [b.2] b.1
    loop b I (n+1) = listedKeys I.2.2 z.2 ++ loop b (collapse I z.1) n := by
  rw [loop,Function.iterate_succ_apply]
  simp only [advance,ite_eq_right h,List.nil_append]
  exact prefix_finish b _ _ _

theorem loop_sub : loop b I n ⊆ I.2.2.map Prod.fst := by
  induction n generalizing I with
  | zero => exact (terminal_sublist I b.2).subset
  | succ n ih =>
    by_cases h : done I b.2 = true
    · rw [loop_done b I _ h]
      exact (terminal_sublist I b.2).subset
    rw [loop_next b I _ h]
    intro k hk
    rcases List.mem_append.mp hk with hk | hk
    · exact (listedKeys_sublist _ _).subset hk
    · exact (collapse_paid_keys I _).subset (ih _ hk)

/-- The bound holds without validity or feasibility assumptions. -/
private theorem state_bound (ticks : List ℕ) (hn : n ≤ ticks.length) :
    let s := (advance b)^[n] (I,[])
    (encInput s.1).length ≤ (encInput I).length ∧
      (s.1.2.2.map Prod.fst).Sublist (I.2.2.map Prod.fst) ∧
      s.2.Sublist (ticks.flatMap fun _ => I.2.2.map Prod.fst) := by
  induction ticks using List.reverseRecOn generalizing n with
  | nil =>
    have : n = 0 := by simpa using hn
    subst n
    exact ⟨le_rfl,List.Sublist.refl _,List.nil_sublist _⟩
  | append_singleton ticks t ih =>
    cases n with
    | zero => exact ⟨le_rfl,List.Sublist.refl _,List.nil_sublist _⟩
    | succ n =>
      obtain ⟨hl,hk,ha⟩ := ih n (by simpa using hn)
      rw [Function.iterate_succ_apply']
      simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      unfold advance
      split
      · exact ⟨hl,hk,ha.trans (List.sublist_append_left ..)⟩
      · exact ⟨(collapse_length _ _).trans hl,(collapse_paid_keys _ _).trans hk,
          ha.append ((listedKeys_sublist _ _).trans hk)⟩

@[fun_prop] theorem loop_time :
    ComputableInPolyTime (fun z : Data × Input => loop z.1 z.2 z.2.1.length)
      (encProd encData encInput) encNames := by
  have hb := ComputableInPolyTime.fst encData encInput
  have hi := ComputableInPolyTime.snd encData encInput
  have hn := (ComputableInPolyTime.length encNat).comp hi.fst'
  have hs := hi.prod (ComputableInPolyTime.const (encOut := encNames) [])
  have hk := (ComputableInPolyTime.fst encNat (encProd encNat encNat)).map.comp hi.snd'.snd'
  have ha := ComputableInPolyTime.flatMapWith
    (ComputableInPolyTime.fst encNames encNat) hk hi.fst'
  have ht : ComputableInPolyTime
      (fun z : Data × Input => (advance z.1)^[z.2.1.length] (z.2,[]))
      (encProd encData encInput) encState := by
    refine ComputableInPolyTime.iterateWith (step := advance) hb hn hs advance_time
      (hi.prod ha).polyBounded_length ?_
    intro z k h
    obtain ⟨hl,_,hsub⟩ := state_bound z.1 z.2 k z.2.1 h
    have ha' := length_encList_sublist encNat hsub
    simp only [encState,length_encProd]
    simp only [encInput,length_encProd] at hl
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hl) 1) ha'
  exact finish_time.comp (hb.prod ht)

end MAP.Backend.Saving
