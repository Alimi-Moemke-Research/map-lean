/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Input
public import ScaledWeight
public import MovePairs
public import MAP.RoundMove

/-!
# Translating trial keys to odd labels

The free and paid tables have independent key spaces. Only paid labels
can have odd weight, so keys from the paid table suffice to encode
every choice of labels for deletion and promotion.
-/

@[expose] public section
namespace MAP.Backend

open Finset MAP.EvenCuts

/-- Decode paid keys in the common label type for scaled capacities. -/
def paidSet (I : Input) (xs : List ℕ) : Finset (Entry I.2.1 ⊕ Entry I.2.2) :=
  (selection I.2.2 xs).map Function.Embedding.inr

@[simp] theorem mem_paidSet (I : Input) (xs : List ℕ) {e : Entry I.2.2} :
    Sum.inr e ∈ paidSet I xs ↔ e.val.1 ∈ xs := by
  simp [paidSet]

@[simp] theorem notMem_paidSet (I : Input) (xs : List ℕ) {f : Entry I.2.1} :
    Sum.inl f ∉ paidSet I xs := by
  simp [paidSet]

variable {I : Input} {O H d p : List ℕ}

theorem paidSet_mono (I : Input) (hs : d ⊆ H) : paidSet I d ⊆ paidSet I H := by
  intro e he
  cases e with
  | inl f => exact (notMem_paidSet I d he).elim
  | inr e => exact (mem_paidSet _ _).mpr (hs ((mem_paidSet _ _).mp he))

theorem paidSet_disjoint (I : Input) (hd : Disjoint d.toFinset p.toFinset) :
    Disjoint (paidSet I d) (paidSet I p) := by
  rw [paidSet,paidSet,Finset.disjoint_map,Finset.disjoint_left]
  intro e he hf
  exact Finset.disjoint_left.mp hd (List.mem_toFinset.mpr ((mem_selection _ _).mp he))
    (List.mem_toFinset.mpr ((mem_selection _ _).mp hf))

theorem paidSet_card (h : Valid I) (hn : d.Nodup)
    (hd : ∀ i ∈ d, i ∈ I.2.2.map Prod.fst) : (paidSet I d).card = d.length := by
  rw [paidSet,card_map,selection_card h.2 hn hd]

theorem candidates_scaledWeight
    (h : Disjoint (selection I.2.2 O) (selection I.2.2 H)) :
    candidates (scaledWeight I O H) = paidSet I H := by
  ext e
  rw [mem_candidates]
  cases e with
  | inl f => simp
  | inr e =>
    by_cases he : e.val.1 ∈ O
    · have hne : e.val.1 ∉ H := fun hh =>
        Finset.disjoint_left.mp h ((mem_selection _ _).mpr he) ((mem_selection _ _).mpr hh)
      simp [he,hne]
    · by_cases hh : e.val.1 ∈ H <;> simp [he,hh]

/-- Declared keys and the uniqueness of paid row keys ensure that the
decoded cardinalities are exactly the trial lengths. -/
theorem trials_sound_labels (h : Valid I)
    (hOH : Disjoint (selection I.2.2 O) (selection I.2.2 H))
    (hH : ∀ i ∈ H, i ∈ I.2.2.map Prod.fst) (ht : (d,p) ∈ trials H) :
    paidSet I d ⊆ candidates (scaledWeight I O H) ∧
    paidSet I p ⊆ candidates (scaledWeight I O H) ∧
    Disjoint (paidSet I d) (paidSet I p) ∧
    ((paidSet I d).card = 1 ∨ (paidSet I d).card = 2) ∧
    (paidSet I p).card ≤ 2 * (paidSet I d).card := by
  obtain ⟨hnd,hnp,hd,hp,hdis,hs,hc⟩ := trials_sound ht
  rw [candidates_scaledWeight hOH,paidSet_card h hnd (fun i hi => hH i (hd hi)),
    paidSet_card h hnp (fun i hi => hH i (hp hi))]
  exact ⟨paidSet_mono I hd,paidSet_mono I hp,paidSet_disjoint I hdis,hs,hc⟩

/-- Every abstract choice of odd labels is represented by some trial,
even when the list H includes repetitions or undeclared keys. -/
theorem trials_complete_labels (h : Valid I)
    (hOH : Disjoint (selection I.2.2 O) (selection I.2.2 H))
    {D P : Finset (Entry I.2.1 ⊕ Entry I.2.2)}
    (hd : D ⊆ candidates (scaledWeight I O H)) (hp : P ⊆ candidates (scaledWeight I O H))
    (hdis : Disjoint D P) (hs : D.card = 1 ∨ D.card = 2) (hc : P.card ≤ 2 * D.card) :
    ∃ d p, (d,p) ∈ trials H ∧ paidSet I d = D ∧ paidSet I p = P := by
  rw [candidates_scaledWeight hOH,paidSet] at hd hp
  obtain ⟨X,hX,rfl⟩ := Finset.subset_map_iff.mp hd
  obtain ⟨Y,hY,rfl⟩ := Finset.subset_map_iff.mp hp
  simp only [card_map,Finset.disjoint_map] at hs hc hdis
  let K : Entry I.2.2 ↪ ℕ := ⟨_,key_injective h.2⟩
  have sub {R : Finset (Entry I.2.2)} (hr : R ⊆ selection I.2.2 H) :
      R.map K ⊆ H.toFinset := by
    intro i hi
    obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp hi
    exact List.mem_toFinset.mpr ((mem_selection _ _).mp (hr he))
  have decode {xs : List ℕ} {R : Finset (Entry I.2.2)} (he : xs.toFinset = R.map K) :
      selection I.2.2 xs = R := by
    ext e
    rw [mem_selection,← List.mem_toFinset,he]
    exact Finset.mem_map' K
  obtain ⟨d,p,ht,hde,hpe⟩ := trials_complete (sub hX) (sub hY)
    ((Finset.disjoint_map K).mpr hdis) (by simpa only [card_map] using hs)
    (by simpa only [card_map] using hc)
  exact ⟨d,p,ht,by rw [paidSet,decode hde],by rw [paidSet,decode hpe]⟩

end MAP.Backend
