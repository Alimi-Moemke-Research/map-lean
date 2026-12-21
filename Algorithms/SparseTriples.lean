/- SPDX-License-Identifier: Apache-2.0 -/
module

public import SparseRemoval
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.Basic

/-!
# Enumerating shores with exactly three medium labels

Under the lower bound of three, removing three medium labels exposes
either the empty shore or a tight shore. Every oriented tight shore is
recovered by removing its boundary. Indeed, any extra vertices outside
the root component would have no fixed or medium crossing edge.
-/

@[expose] public section
namespace MAP.Backend.Thin

open Finset Cslib.Multigraph Cslib.WeightedCut Turing.MultiTapeTM

def deletionLists (M : List ℕ) : List (List ℕ) :=
  M.flatMap fun i => M.flatMap fun j => M.map fun k => [i,j,k]

def triples (I : Input) (T M : List ℕ) : List (List ℕ) :=
  ((deletionLists M).map (away I T M)).filter fun row => !row.isEmpty

@[fun_prop] theorem deletionLists_polytime :
    ComputableInPolyTime deletionLists encNames (encList encNames) := by
  unfold deletionLists
  fun_prop

@[fun_prop] theorem triples_polytime :
    ComputableInPolyTime (fun x : TripleInput => triples x.1.1 x.1.2 x.2)
      encTripleInput (encList encNames) := by
  have hm := ComputableInPolyTime.snd (encProd encInput encNames) encNames
  have hd := deletionLists_polytime.comp hm
  have ha := ComputableInPolyTime.mapWith away_polytime ComputableInPolyTime.id' hd
  exact ComputableInPolyTime.filterWithInput ha (by fun_prop)

theorem mem_triples {I : Input} {T M row : List ℕ} :
    row ∈ triples I T M ↔
      (∃ D ∈ deletionLists M, away I T M D = row) ∧ row ≠ [] := by
  simp [triples]

theorem triples_sublist {I : Input} {T M row : List ℕ} (h : row ∈ triples I T M) :
    row.Sublist I.1 := by
  obtain ⟨⟨D,_,rfl⟩,_⟩ := mem_triples.mp h
  exact away_sublist ..

private theorem deletion_card {vs : List ℕ} {t : Table} (ht : ValidTable vs t)
    {D M : List ℕ} (hd : D ∈ deletionLists M) : (selection t D).card ≤ 3 := by
  have hsub : (selection t D).image (fun e => e.val.1) ⊆ D.toFinset := by
    intro k hk
    obtain ⟨e,he,rfl⟩ := mem_image.mp hk
    exact List.mem_toFinset.mpr ((mem_selection _ _).mp he)
  rw [← card_image_of_injective _ (key_injective ht)]
  refine (card_le_card hsub).trans ((List.toFinset_card_le D).trans ?_)
  simp only [deletionLists,List.mem_flatMap,List.mem_map] at hd
  obtain ⟨i,_,j,_,k,_,rfl⟩ := hd
  exact le_rfl

private theorem deletion_exists {vs : List ℕ} {t : Table} (ht : ValidTable vs t)
    {M : List ℕ} {B : Finset (Entry t)} (hb : B ⊆ selection t M) (hc : B.card = 3) :
    ∃ D ∈ deletionLists M, selection t D = B := by
  obtain ⟨D,hn,hkey,he⟩ := selection_surjective ht B
  have hd := selection_card ht hn hkey
  rw [he,hc] at hd
  have hs : D ⊆ M := by
    intro k hk
    obtain ⟨e,rfl⟩ := mem_keys_iff.mp (hkey k hk)
    exact (mem_selection _ _).mp (hb (he ▸ (mem_selection _ _).mpr hk))
  obtain ⟨i,j,k,rfl⟩ := List.length_eq_three.mp hd.symm
  refine ⟨_,?_,he⟩
  simp only [deletionLists,List.mem_flatMap,List.mem_map]
  exact ⟨i,hs (by simp),j,hs (by simp),k,hs (by simp),rfl⟩

private theorem not_cut_sdiff {V L : Type} [Fintype V] [Fintype L] [DecidableEq V]
    {ends : L → Sym2 V} {S U : Finset V} (hs : S ⊆ U) {e : L}
    (he : e ∈ edgeCut ends S ↔ e ∈ edgeCut ends U) :
    e ∉ edgeCut ends (U \ S) := by
  intro hc
  obtain ⟨a,ha,b,hb,h⟩ := mem_edgeCut.mp hc
  obtain ⟨ha',ha''⟩ := mem_sdiff.mp ha
  have hnot := mem_compl.mp hb
  simp only [mem_sdiff] at hnot
  have hs' : b ∈ S → b ∈ U := fun h => hs h
  rw [EvenCuts.mem_cut_of_eq h,EvenCuts.mem_cut_of_eq h] at he
  tauto

private theorem unique_shore {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq E] {G : Network V F E} {T M : Finset E}
    (h3 : ∀ S : Finset V, IsNonTrivialCut S →
      (edgeCut G.free S).card + (edgeCut G.paid S ∩ T).card = 0 →
      3 ≤ (edgeCut G.paid S ∩ M).card)
    {S U : Finset V} (hs : S ⊆ U) {r : V} (hr : r ∉ U)
    (hz : (edgeCut G.free S).card + (edgeCut G.paid S ∩ T).card = 0)
    (hz' : (edgeCut G.free U).card + (edgeCut G.paid U ∩ T).card = 0)
    (hb : edgeCut G.paid S ∩ M = edgeCut G.paid U ∩ M) : U = S := by
  refine Subset.antisymm ?_ hs
  intro v hv
  by_contra hn
  have hc : IsNonTrivialCut (U \ S) := by
    refine ⟨⟨v,mem_sdiff.mpr ⟨hv,hn⟩⟩,fun h => hr ?_⟩
    exact (mem_sdiff.mp (show r ∈ U \ S by rw [h]; simp)).1
  simp only [Nat.add_eq_zero_iff,card_eq_zero] at hz hz'
  have hf : edgeCut G.free (U \ S) = ∅ :=
    eq_empty_of_forall_notMem fun f => not_cut_sdiff hs (by rw [hz.1,hz'.1])
  have no (L : Finset E) (he : edgeCut G.paid S ∩ L = edgeCut G.paid U ∩ L) :
      edgeCut G.paid (U \ S) ∩ L = ∅ := by
    apply eq_empty_of_forall_notMem
    intro e he'
    obtain ⟨hcut,hl⟩ := mem_inter.mp he'
    apply not_cut_sdiff hs _ hcut
    simpa only [mem_inter,hl,and_true] using
      (show e ∈ edgeCut G.paid S ∩ L ↔ e ∈ edgeCut G.paid U ∩ L by rw [he])
  have ht := no T (hz.2.trans hz'.2.symm)
  have bound := h3 _ hc (by simp [hf,ht])
  simp [no M hb] at bound

variable (I : Input) (T M : List ℕ) (h : Valid I) (hv : I.1 ≠ [])
    (h3 : ∀ S : Finset (Vtx I), IsNonTrivialCut S →
      (edgeCut (network I h).free S).card +
        (edgeCut (network I h).paid S ∩ selection I.2.2 T).card = 0 →
      3 ≤ (edgeCut (network I h).paid S ∩ selection I.2.2 M).card)

include hv h3

/-- Deleting a list of three medium keys either exposes no shore or
exposes a shore whose boundary consists of precisely those labels. -/
theorem away_boundary {D : List ℕ} (hd : D ∈ deletionLists M)
    (hu : away I T M D ≠ []) :
    let U := shore I (away I T M D)
    IsNonTrivialCut U ∧
    edgeCut (network I h).paid U ∩ selection I.2.2 M = selection I.2.2 D ∧
    (selection I.2.2 D).card = 3 := by
  obtain ⟨hr,hz,hs⟩ := away_spec I T M D h hv
  have hc : IsNonTrivialCut (shore I (away I T M D)) := by
    refine ⟨?_,fun he => hr (by rw [he]; exact mem_univ _)⟩
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ hu
    exact ⟨⟨x,(away_sublist I T M D).subset hx⟩,(mem_shore _ _).mpr hx⟩
  have hle := (deletion_card h.2 hd).trans (h3 _ hc hz)
  exact ⟨hc,eq_of_subset_of_card_le hs hle,
    le_antisymm (deletion_card h.2 hd) ((h3 _ hc hz).trans (card_le_card hs))⟩

/-- The output enumerates exactly the tight three-edge shores on the
side away from the first declared vertex. -/
theorem triples_spec (S : Finset (Vtx I)) :
    (∃ row ∈ triples I T M, shore I row = S) ↔
      IsNonTrivialCut S ∧
      (edgeCut (network I h).free S).card +
        (edgeCut (network I h).paid S ∩ selection I.2.2 T).card = 0 ∧
      (edgeCut (network I h).paid S ∩ selection I.2.2 M).card = 3 ∧
      ∀ v ∈ S, v.val ≠ I.1.headD 0 := by
  constructor
  · rintro ⟨row,hrow,rfl⟩
    obtain ⟨⟨D,hd,rfl⟩,hne⟩ := mem_triples.mp hrow
    obtain ⟨hr,hz,_⟩ := away_spec I T M D h hv
    obtain ⟨hc,he,hsize⟩ := away_boundary I T M h hv h3 hd hne
    refine ⟨hc,hz,by rw [he,hsize],?_⟩
    intro v hv' hroot
    have heq : v = root I hv := Subtype.ext hroot
    exact hr (heq ▸ hv')
  · rintro ⟨hc,hz,hsize,hr⟩
    obtain ⟨D,hd,he⟩ := deletion_exists h.2 inter_subset_right hsize
    have hs := subset_away I T M D h hv S (fun h => hr _ h rfl) hz he.ge
    have hne : away I T M D ≠ [] := by
      intro hnil
      obtain ⟨a,ha⟩ := hc.1
      have := hs ha
      simp [hnil] at this
    obtain ⟨hroot,hz',_⟩ := away_spec I T M D h hv
    obtain ⟨_,hb,_⟩ := away_boundary I T M h hv h3 hd hne
    exact ⟨_,mem_triples.mpr ⟨⟨D,hd,rfl⟩,hne⟩,
      unique_shore h3 hs hroot hz hz' (he.symm.trans hb.symm)⟩

end MAP.Backend.Thin
