/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Input
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Enumerating changes of bounded size

A change selects one or two keys for deletion and at most twice as many
other keys for promotion. We enumerate these sets by listing tuples of
bounded length, reading each chosen set in input order, and dropping
duplicates. Both tuple bounds are constants independent of the input.
-/

@[expose] public section
namespace MAP.Backend

open Finset Cslib.Complexity Turing.MultiTapeTM

/-- Tuples of length at most n, allowing repeated keys. -/
def boundedTuples : ℕ → List ℕ → List (List ℕ)
  | 0, _ => [[]]
  | n+1, xs => [] :: xs.flatMap fun i => (boundedTuples n xs).map (i :: ·)

/-- Select each key at its last occurrence in the input order. -/
def shortSublists (n : ℕ) (xs : List ℕ) : List (List ℕ) :=
  ((boundedTuples n xs).map fun ys => (xs.filter fun x => decide (x ∈ ys)).dedup).dedup

def trialOK (p : List ℕ × List ℕ) : Bool :=
  (p.1.all fun i => decide (i ∉ p.2)) &&
    decide (p.1.length = 1 ∨ p.1.length = 2) &&
    decide (p.2.length ≤ p.1.length + p.1.length)

/-- All choices of keys for deletion and promotion satisfying the size constraints. -/
def trials (xs : List ℕ) : List (List ℕ × List ℕ) :=
  (shortSublists 2 xs ×ˢ shortSublists 4 xs).filter trialOK

variable {xs ys D P : List ℕ} {n : ℕ}

theorem mem_boundedTuples :
    ys ∈ boundedTuples n xs ↔ ys ⊆ xs ∧ ys.length ≤ n := by
  induction n generalizing ys with
  | zero => cases ys <;> simp [boundedTuples]
  | succ n ih =>
    cases ys with
    | nil => simp [boundedTuples]
    | cons a ys =>
      simp [boundedTuples,ih,List.cons_subset, and_assoc]

private theorem selected_toFinset (h : ys ⊆ xs) :
    (xs.filter fun x => decide (x ∈ ys)).dedup.toFinset = ys.toFinset := by
  ext i
  simp only [List.mem_toFinset,List.mem_dedup,List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun hy => ⟨h hy,hy⟩⟩

theorem shortSublists_sound (h : ys ∈ shortSublists n xs) :
    ys.Nodup ∧ ys.Sublist xs ∧ ys.length ≤ n := by
  obtain ⟨zs,hz,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp h)
  obtain ⟨hs,hl⟩ := mem_boundedTuples.mp hz
  refine ⟨List.nodup_dedup _,(List.dedup_sublist _).trans List.filter_sublist,?_⟩
  rw [← List.toFinset_card_of_nodup (List.nodup_dedup _),selected_toFinset hs]
  exact (List.toFinset_card_le _).trans hl

theorem shortSublists_complete {S : Finset ℕ} (h : S ⊆ xs.toFinset) (hc : S.card ≤ n) :
    ∃ ys ∈ shortSublists n xs, ys.toFinset = S := by
  have hsub : S.toList ⊆ xs := fun _ hi => List.mem_toFinset.mp (h (mem_toList.mp hi))
  refine ⟨_,List.mem_dedup.mpr (List.mem_map.mpr
    ⟨S.toList,mem_boundedTuples.mpr ⟨hsub,by rwa [length_toList]⟩,rfl⟩),?_⟩
  exact (selected_toFinset hsub).trans (toList_toFinset _)

theorem trialOK_iff : trialOK (D,P) = true ↔ Disjoint D.toFinset P.toFinset ∧
    (D.length = 1 ∨ D.length = 2) ∧ P.length ≤ 2 * D.length := by
  simp only [trialOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    and_assoc, two_mul, Finset.disjoint_left, List.mem_toFinset]

theorem mem_trials :
    (D,P) ∈ trials xs ↔ D ∈ shortSublists 2 xs ∧ P ∈ shortSublists 4 xs ∧
      Disjoint D.toFinset P.toFinset ∧ (D.length = 1 ∨ D.length = 2) ∧
      P.length ≤ 2 * D.length := by
  simp [trials,trialOK_iff,and_assoc]

theorem trials_nodup (xs : List ℕ) : (trials xs).Nodup := by
  have hn (n : ℕ) : (shortSublists n xs).Nodup := List.nodup_dedup _
  exact ((hn 2).product (hn 4)).filter _

theorem trials_sublists (h : (D,P) ∈ trials xs) : D.Sublist xs ∧ P.Sublist xs := by
  obtain ⟨hd,hp,_⟩ := mem_trials.mp h
  exact ⟨(shortSublists_sound hd).2.1,(shortSublists_sound hp).2.1⟩

theorem trials_sound (h : (D,P) ∈ trials xs) :
    D.Nodup ∧ P.Nodup ∧ D ⊆ xs ∧ P ⊆ xs ∧ Disjoint D.toFinset P.toFinset ∧
      (D.length = 1 ∨ D.length = 2) ∧ P.length ≤ 2 * D.length := by
  obtain ⟨hd,hp,ht⟩ := mem_trials.mp h
  obtain ⟨hnd,hsd,_⟩ := shortSublists_sound hd
  obtain ⟨hnp,hsp,_⟩ := shortSublists_sound hp
  exact ⟨hnd,hnp,hsd.subset,hsp.subset,ht⟩

theorem trials_complete {D P : Finset ℕ}
    (hd : D ⊆ xs.toFinset) (hp : P ⊆ xs.toFinset) (hdis : Disjoint D P)
    (hs : D.card = 1 ∨ D.card = 2) (hc : P.card ≤ 2 * D.card) :
    ∃ d p, (d,p) ∈ trials xs ∧ d.toFinset = D ∧ p.toFinset = P := by
  obtain ⟨d,hds,hde⟩ := shortSublists_complete (n := 2) hd (by omega)
  obtain ⟨p,hps,hpe⟩ := shortSublists_complete (n := 4) hp (by omega)
  refine ⟨d,p,mem_trials.mpr ⟨hds,hps,?_⟩,hde,hpe⟩
  rw [← List.toFinset_card_of_nodup (shortSublists_sound hds).1,
    ← List.toFinset_card_of_nodup (shortSublists_sound hps).1,hde,hpe]
  exact ⟨hdis,hs,hc⟩

@[fun_prop] theorem boundedTuples_polytime (n : ℕ) :
    ComputableInPolyTime (boundedTuples n) encNames (encList encNames) := by
  induction n with
  | zero =>
    show ComputableInPolyTime (fun xs => boundedTuples 0 xs) _ _
    simp only [boundedTuples]
    fun_prop
  | succ n ih =>
    show ComputableInPolyTime (fun xs => boundedTuples (n+1) xs) _ _
    simp only [boundedTuples]
    fun_prop

@[fun_prop] theorem shortSublists_polytime (n : ℕ) :
    ComputableInPolyTime (shortSublists n) encNames (encList encNames) := by
  unfold shortSublists
  fun_prop

@[fun_prop] theorem trialOK_polytime :
    ComputableInPolyTime trialOK (encProd encNames encNames) encBool := by
  unfold trialOK
  fun_prop

@[fun_prop] theorem trials_polytime :
    ComputableInPolyTime trials encNames (encList (encProd encNames encNames)) := by
  change ComputableInPolyTime (fun xs => ((shortSublists 2 xs).flatMap fun D =>
    (shortSublists 4 xs).map fun P => (D,P)).filter trialOK) _ _
  fun_prop

end MAP.Backend
