/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WeightChange
public import MAP.RoundMove
public import MovePairs

/-!
# Trials for odd capacities on a labelled weighted graph

The labels with odd current capacity are exactly the rows selected
by the odd keys. For a valid table the key map is injective, so passing
between labels and keys preserves both sizes and disjointness.
-/

@[expose] public section
namespace MAP.Backend.WCut

open Finset MAP.EvenCuts

def current (t : Table) (W : Weights) (s : HalfState) (e : Entry t) : ℕ :=
  value W s e.val.1

theorem candidates_current (t : Table) (W : Weights) (s : HalfState) :
    candidates (current t W s) = selection t (oddKeys t W s) := by
  ext e
  simp only [mem_candidates,mem_selection,mem_oddKeys,current]

variable {vs : List ℕ} {t : Table}

/-- Every trial on the odd keys satisfies the combinatorial conditions of
a move. Preserving the cut bound is checked separately. -/
theorem weight_trials_sound (h : ValidTable vs t) (W : Weights) (s : HalfState)
    {d p : List ℕ} (ht : (d,p) ∈ trials (oddKeys t W s)) :
    selection t d ⊆ candidates (current t W s) ∧
    selection t p ⊆ candidates (current t W s) ∧
    Disjoint (selection t d) (selection t p) ∧
    ((selection t d).card = 1 ∨ (selection t d).card = 2) ∧
    (selection t p).card ≤ 2 * (selection t d).card := by
  obtain ⟨hnd,hnp,hd,hp,hdis,hs,hc⟩ := trials_sound ht
  have hall := oddKeys_subset t W s
  have sub {xs : List ℕ} (hx : xs ⊆ oddKeys t W s) :
      selection t xs ⊆ selection t (oddKeys t W s) :=
    fun _ he => (mem_selection _ _).mpr (hx ((mem_selection _ _).mp he))
  rw [candidates_current,selection_card h hnd (fun _ hi => hall (hd hi)),
    selection_card h hnp (fun _ hi => hall (hp hi))]
  refine ⟨sub hd,sub hp,Finset.disjoint_left.mpr ?_,hs,hc⟩
  intro e he hf
  exact Finset.disjoint_left.mp hdis (List.mem_toFinset.mpr ((mem_selection _ _).mp he))
    (List.mem_toFinset.mpr ((mem_selection _ _).mp hf))

/-- Every pair of odd label sets of the prescribed sizes is named by a
trial on the odd keys. -/
theorem weight_trials_complete (h : ValidTable vs t) (W : Weights) (s : HalfState)
    {D P : Finset (Entry t)}
    (hd : D ⊆ candidates (current t W s)) (hp : P ⊆ candidates (current t W s))
    (hdis : Disjoint D P) (hs : D.card = 1 ∨ D.card = 2) (hc : P.card ≤ 2 * D.card) :
    ∃ d p, (d,p) ∈ trials (oddKeys t W s) ∧ selection t d = D ∧ selection t p = P := by
  rw [candidates_current] at hd hp
  let K : Entry t ↪ ℕ := ⟨_,key_injective h⟩
  have sub {R : Finset (Entry t)} (hr : R ⊆ selection t (oddKeys t W s)) :
      R.map K ⊆ (oddKeys t W s).toFinset := by
    intro i hi
    obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp hi
    exact List.mem_toFinset.mpr ((mem_selection _ _).mp (hr he))
  have decode {xs : List ℕ} {R : Finset (Entry t)} (he : xs.toFinset = R.map K) :
      selection t xs = R := by
    ext e
    rw [mem_selection,← List.mem_toFinset,he]
    exact Finset.mem_map' K
  obtain ⟨d,p,ht,hde,hpe⟩ := trials_complete (sub hd) (sub hp)
    ((Finset.disjoint_map K).mpr hdis) (by simpa only [card_map] using hs)
    (by simpa only [card_map] using hc)
  exact ⟨d,p,ht,decode hde,decode hpe⟩

end MAP.Backend.WCut
