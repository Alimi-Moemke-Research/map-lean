/- SPDX-License-Identifier: Apache-2.0 -/
module

public import HalfState
public import MAP.EvenRounding
public import MAP.RevHalfMove
public import MAP.RoundRun
public import MAP.Half
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-!
# Bounded search and iteration for half-integral rounding

A state contains the paid keys of value one and of value one half.
At each step we test all deletions and promotions allowed by the size
constraints. The first passing pair gives a move. The empty fallback
preserves the capacities when no half-link remains.
-/

@[expose] public section
namespace MAP.Backend

open Finset MAP.EvenCuts Cslib.Complexity Turing.MultiTapeTM

abbrev CutCheck := Input → List ℕ → List ℕ → Bool

def CheckTime (test : CutCheck) : Prop :=
  ComputableInPolyTime (fun x : (Input × List ℕ) × List ℕ => test x.1.1 x.1.2 x.2)
    (encProd (encProd encInput encNames) encNames) encBool

def CheckSpec (test : CutCheck) : Prop :=
  ∀ (I : Input) (O H : List ℕ) (h : Valid I),
    Disjoint (selection I.2.2 O) (selection I.2.2 H) →
      (test I O H = true ↔ Safe (Half.ends (network I h)) (scaledWeight I O H) 4)

variable (test : CutCheck) (I : Input) (s : HalfState)

def checkTrial (trial : HalfState) : Bool :=
  let z := updateHalf I s trial
  test I z.1 z.2

def choices : List HalfState := (trials s.2).filter (checkTrial test I s)
def chosen : HalfState := (choices test I s).headD ([],[])
def halfStep : HalfState := updateHalf I s (chosen test I s)
def halfStart : HalfState := updateHalf I s ([],[])

def halfRun : HalfState :=
  (halfStep test I)^[I.2.2.length] (halfStart I s)

theorem halfStep_polytime (ht : CheckTime test) :
    ComputableInPolyTime (fun x : Input × HalfState => halfStep test x.1 x.2)
      (encProd encInput encHalfState) encHalfState := by
  let src := encProd encInput encHalfState
  have pi := ComputableInPolyTime.fst encInput encHalfState
  have ps := ComputableInPolyTime.snd encInput encHalfState
  have xs := trials_polytime.comp ps.snd'
  have pp := ComputableInPolyTime.fst src encHalfState
  have z := updateHalf_polytime
  unfold CheckTime at ht
  have ht' := ht.comp ((pp.fst'.prod z.fst').prod z.snd')
  have hf := ComputableInPolyTime.filterWithInput (encA := encHalfState)
    (test := fun x : Input × HalfState => checkTrial test x.1 x.2) xs ht'
  have hc := (ComputableInPolyTime.headD (encA := encHalfState) ([],[])).comp hf
  have hid := pi.prod ps
  have h := updateHalf_polytime.comp (hid.prod hc)
  exact h

theorem halfRun_sublist (n : ℕ) :
    let a := (halfStep test I)^[n] (halfStart I s)
    a.1.Sublist (I.2.2.map Prod.fst) ∧ a.2.Sublist (I.2.2.map Prod.fst) := by
  cases n with
  | zero => exact updateHalf_sublist _ _ _
  | succ n =>
    rw [Function.iterate_succ_apply']
    exact updateHalf_sublist _ _ _

theorem halfRun_polytime (ht : CheckTime test) :
    ComputableInPolyTime (fun x : Input × HalfState => halfRun test x.1 x.2)
      (encProd encInput encHalfState) encHalfState := by
  have pi := ComputableInPolyTime.fst encInput encHalfState
  have keys : ComputableInPolyTime (fun x : Input × HalfState => x.1.2.2.map Prod.fst)
      (encProd encInput encHalfState) encNames := by fun_prop
  have hn := (ComputableInPolyTime.length encRow (encL := encTable)).comp pi.snd'.snd'
  have start : ComputableInPolyTime (fun x : Input × HalfState => halfStart x.1 x.2)
      (encProd encInput encHalfState) encHalfState := by
    exact updateHalf_polytime.comp
      (g := fun x : Input × HalfState => (x,([],[])))
      (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const ([],[])))
  have bound := (keys.prod keys).polyBounded_length
  refine ComputableInPolyTime.iterateWith (step := halfStep test)
    pi hn start (halfStep_polytime test ht) bound ?_
  intro x n _
  obtain ⟨hl,hr⟩ := halfRun_sublist test x.1 x.2 n
  simp only [encHalfState,length_encProd]
  exact Nat.add_le_add (Nat.add_le_add_right
    (Nat.mul_le_mul_left 2 (length_encList_sublist encNat hl)) 1)
    (length_encList_sublist encNat hr)

def stateWeight : Entry I.2.1 ⊕ Entry I.2.2 → ℕ := scaledWeight I s.1 s.2

def properHalf : Prop := cleanHalf I s ∧ ∀ i ∈ s.2, i ∈ I.2.2.map Prod.fst

variable (h : Valid I) (ht : CheckSpec test)

include h ht in
theorem checkTrial_spec (hc : cleanHalf I s) (t : HalfState) (hm : t ∈ trials s.2) :
    checkTrial test I s t = true ↔ Safe (Half.ends (network I h))
      (change (stateWeight I s) (paidSet I t.1) (paidSet I t.2)) 4 := by
  dsimp only [checkTrial]
  rw [ht _ _ _ h (cleanHalf_update hc t),scaledWeight_updateHalf hc hm]
  rfl

include h ht in
theorem choices_nonempty (hc : cleanHalf I s)
    (hs : Safe (Half.ends (network I h)) (stateWeight I s) 4)
    (hn : (candidates (stateWeight I s)).Nonempty) : choices test I s ≠ [] := by
  obtain ⟨D,P,m⟩ := RevHalf.move_exists hs (dvd_refl 4) hn
  obtain ⟨d,p,hm,rfl,rfl⟩ :=
    trials_complete_labels h hc m.down m.up m.disjoint m.size m.cost
  exact List.ne_nil_of_mem (a := (d,p))
    (List.mem_filter.mpr ⟨hm,(checkTrial_spec test I s h ht hc (d,p) hm).mpr m.safe⟩)

include h ht in
theorem halfStep_spec (hi : properHalf I s)
    (hs : Safe (Half.ends (network I h)) (stateWeight I s) 4) :
    properHalf I (halfStep test I s) ∧
    (if candidates (stateWeight I s) = ∅ then stateWeight I (halfStep test I s) = stateWeight I s
     else ∃ D P, Move (Half.ends (network I h)) (stateWeight I s) 4 D P ∧
       stateWeight I (halfStep test I s) = change (stateWeight I s) D P) := by
  refine ⟨⟨cleanHalf_update hi.1 _,fun _ hx => (updateHalf_sublist _ _ _).2.subset hx⟩,?_⟩
  split
  next he =>
    have hn : choices test I s = [] := by
      by_contra hn
      obtain ⟨⟨d,p⟩,hm⟩ := List.exists_mem_of_ne_nil _ hn
      obtain ⟨hd,_,_,sz,_⟩ :=
        trials_sound_labels h hi.1 hi.2 (List.mem_filter.mp hm).1
      have hh := card_le_card hd
      unfold stateWeight at he
      rw [he,card_empty] at hh
      omega
    unfold halfStep chosen stateWeight
    rw [hn,List.headD_nil,scaledWeight_updateHalf_nil]
  next he =>
    have hn := choices_nonempty test I s h ht hi.1 hs (ne_empty_iff_nonempty.mp he)
    have hm : chosen test I s ∈ choices test I s := by
      unfold chosen
      cases heq : choices test I s with
      | nil => exact False.elim (hn heq)
      | cons => exact List.mem_cons_self
    obtain ⟨hm,hpass⟩ := List.mem_filter.mp hm
    have hu := (checkTrial_spec test I s h ht hi.1 _ hm).mp hpass
    obtain ⟨hd,hp,hdis,hsize,hcost⟩ := trials_sound_labels h hi.1 hi.2
      (d := (chosen test I s).1) (p := (chosen test I s).2) hm
    exact ⟨_,_,⟨hd,hp,hdis,hsize,hcost,hu⟩,scaledWeight_updateHalf hi.1 hm⟩

include h ht in
theorem halfRun_spec (hi : cleanHalf I s)
    (hs : Safe (Half.ends (network I h)) (stateWeight I s) 4) :
    Finished (Half.ends (network I h)) (stateWeight I s)
      (stateWeight I (halfRun test I s)) 4 := by
  have he : stateWeight I (halfStart I s) = stateWeight I s :=
    scaledWeight_updateHalf_nil _ _
  have hn : (candidates (stateWeight I s)).card ≤ I.2.2.length := by
    rw [stateWeight,candidates_scaledWeight hi,paidSet,card_map]
    refine (card_le_univ _).trans ?_
    have hc := selection_card h.2 h.2.1 (fun _ hx => hx)
    rw [selection_all,card_univ,List.length_map] at hc
    exact hc.le
  rw [← he] at hs hn ⊢
  exact (finish_iterate _ _ (halfStep test I) (stateWeight I) (properHalf I)
    (fun t => halfStep_spec test I t h ht) _ _ ⟨cleanHalf_update hi _,
      fun _ hx => (updateHalf_sublist _ _ _).2.subset hx⟩ hs hn).2

end MAP.Backend
