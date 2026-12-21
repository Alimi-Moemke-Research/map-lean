/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Half
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Gluing across a three-edge cut

Each child uses the original edge labels. Contracting the complement of a
shore leaves exactly the nonempty subsets of the shore as representatives
of the nontrivial cuts, by choosing the side avoiding the contracted vertex.
-/

@[expose] public section
namespace MAP.Weighted
open Finset Cslib.Multigraph Cslib.WeightedCut MAP.EvenCuts

variable {V F E : Type} (G : Network V F E)

/-- A paid edge is visible after contracting the complement of S if at
least one endpoint lies in S. -/
def Visible (S : Finset V) (e : E) : Prop := ∃ v ∈ S, v ∈ G.paid e

variable [Fintype V] [Fintype F] [Fintype E] [DecidableEq V] [DecidableEq E]

def cutCount (P : Finset E) (S : Finset V) : ℕ :=
  (edgeCut G.free S).card + (edgeCut G.paid S ∩ P).card

/-- All cut inequalities of one contraction, expressed on the parent. -/
def Local (S : Finset V) (P : Finset E) : Prop :=
  ∀ U : Finset V, U ⊆ S → U.Nonempty → 2 ≤ cutCount G P U

/-- On shared labels the first child has priority. The two children will
agree there for each outcome used in the coupling. -/
noncomputable def merge (S : Finset V) (L R : Finset E) : Finset E := by
  classical
  exact univ.filter (fun e => if Visible G S e then e ∈ L else e ∈ R)

variable {G} {P Q L R : Finset E} {S T : Finset V} {e : E}

omit [Fintype V] [Fintype F] [DecidableEq V] in
theorem merge_left (h : Visible G S e) : e ∈ merge G S L R ↔ e ∈ L := by
  classical
  simp [merge,h]

omit [Fintype V] [Fintype F] [DecidableEq V] in
theorem merge_right (h : ¬ Visible G S e) : e ∈ merge G S L R ↔ e ∈ R := by
  classical
  simp [merge,h]

omit [Fintype F] [Fintype E] [DecidableEq E] in
theorem visible_compl (h : ¬ Visible G S e) : Visible G Sᶜ e := by
  obtain ⟨a,b,he⟩ : ∃ a b, G.paid e = s(a,b) := by
    obtain ⟨a,b⟩ := G.paid e
    exact ⟨a,b,rfl⟩
  have ha : a ∈ G.paid e := by simp [he]
  exact ⟨a,mem_compl.mpr (fun hm => h ⟨a,hm,ha⟩),ha⟩

omit [Fintype F] [DecidableEq E] in
theorem visible_both (h : Visible G S e) (h' : Visible G Sᶜ e) :
    e ∈ edgeCut G.paid S := by
  obtain ⟨a,b,he⟩ : ∃ a b, G.paid e = s(a,b) := by
    obtain ⟨a,b⟩ := G.paid e
    exact ⟨a,b,rfl⟩
  obtain ⟨u,hu,hu'⟩ := h
  obtain ⟨v,hv,hv'⟩ := h'
  rw [mem_cut_of_eq he]
  simp only [he,Sym2.mem_iff,mem_compl] at hu' hv' hv
  grind

omit [Fintype F] [DecidableEq E] in
theorem visible_cut (h : e ∈ edgeCut G.paid T) (hs : T ⊆ S) :
    Visible G S e := by
  obtain ⟨a,ha,b,_,he⟩ := (mem_links G.paid).mp h
  exact ⟨a,hs ha,by simp [he]⟩

theorem Local.congr (h : Local G S P) (he : ∀ e, Visible G S e → (e ∈ P ↔ e ∈ Q)) :
    Local G S Q := by
  intro U hu hn
  have heq : edgeCut G.paid U ∩ Q = edgeCut G.paid U ∩ P := by
    ext e
    by_cases hc : e ∈ edgeCut G.paid U
    · simp [hc,he e (visible_cut hc hu)]
    · simp [hc]
  rw [cutCount,heq]
  exact h U hu hn

@[simp] theorem cutCount_compl : cutCount G P Sᶜ = cutCount G P S := by
  simp [cutCount,edgeCut_compl]

def retained (P : Finset E) : F ⊕ E → ℕ
  | .inl _ => 1
  | .inr e => if e ∈ P then 1 else 0

theorem retained_cap :
    cap (Half.ends G) (retained P) S = cutCount G P S := by
  rw [Half.cap_ends]
  simp [retained,cutCount]

/-- Splitting a shore of boundary size at most three requires at least
one internal edge of the selected graph between the parts. -/
private theorem internal_pos (h : Local G S P) (hb : cutCount G P S ≤ 3)
    (hi : (S ∩ T).Nonempty) (hd : (S \ T).Nonempty) :
    1 ≤ between (Half.ends G) (retained P) (S ∩ T) (S \ T) := by
  have hpart := cap_partition (Half.ends G) (retained P) S T
  rw [retained_cap,retained_cap,retained_cap] at hpart
  have h1 := h _ inter_subset_left hi
  have h2 := h _ sdiff_subset hd
  omega

omit [DecidableEq E] [Fintype F] in
private theorem internal_le {D : Type} [Fintype D] (g : D → Sym2 V) (w : D → ℕ)
    (S T : Finset V) :
    between g w (S ∩ T) (S \ T) + between g w (Sᶜ ∩ T) (Sᶜ \ T) ≤ cap g w T := by
  classical
  have sub (A : Finset V) : links g (A ∩ T) (A \ T) ⊆ edgeCut g T := by
    intro e h
    obtain ⟨a,ha,b,hb,he⟩ := (mem_links g).mp h
    exact (mem_cut_of_eq he).mpr (.inl ⟨(mem_inter.mp ha).2,(mem_sdiff.mp hb).2⟩)
  have hd : Disjoint (links g (S ∩ T) (S \ T)) (links g (Sᶜ ∩ T) (Sᶜ \ T)) := by
    apply disjoint_left.mpr
    intro e h h'
    obtain ⟨a,ha,b,hb,he⟩ := (mem_links g).mp h
    rcases (mem_links_of_eq he).mp h' with ⟨h1,_⟩ | ⟨h2,_⟩
    · exact mem_compl.mp (mem_inter.mp h1).1 (mem_inter.mp ha).1
    · exact mem_compl.mp (mem_inter.mp h2).1 (mem_sdiff.mp hb).1
  rw [between,between,← sum_union hd,cap]
  exact sum_le_sum_of_subset_of_nonneg (union_subset (sub _) (sub _)) (fun _ _ _ => Nat.zero_le _)

private theorem split_if_small (h : Local G Sᶜ P) (ht : IsNonTrivialCut T)
    (hs : ¬ 2 ≤ cutCount G P T) :
    (S ∩ T).Nonempty ∧ (S \ T).Nonempty := by
  constructor
  · by_contra hn
    exact hs (h T (fun x hx => mem_compl.mpr (fun h => hn ⟨x,mem_inter.mpr ⟨h,hx⟩⟩)) ht.1)
  · by_contra hn
    apply hs
    rw [← cutCount_compl (S := T)]
    exact h Tᶜ (fun x hx => mem_compl.mpr
      (fun h => hn ⟨x,mem_sdiff.mpr ⟨h,mem_compl.mp hx⟩⟩)) (nontrivial_compl ht).1

theorem feasible_of_local (h : Local G S P) (h' : Local G Sᶜ P)
    (hb : cutCount G P S ≤ 3) : G.Feasible P := by
  intro T ht
  change 2 ≤ cutCount G P T
  by_contra hs
  obtain ⟨hi,hd⟩ := split_if_small h' ht hs
  obtain ⟨hi',hd'⟩ := split_if_small (S := Sᶜ) (by rwa [compl_compl]) ht hs
  have h1 := internal_pos h hb hi hd
  have h2 := internal_pos h' (by rwa [cutCount_compl]) hi' hd'
  have h3 := internal_le (Half.ends G) (retained P) S T
  rw [retained_cap] at h3
  omega

/-- Gluing at any boundary of size at most three. -/
theorem split_glue (hl : Local G S L) (hr : Local G Sᶜ R)
    (hb : (edgeCut G.free S).card + (edgeCut G.paid S).card ≤ 3)
    (ha : ∀ e ∈ edgeCut G.paid S, e ∈ L ↔ e ∈ R) : G.Feasible (merge G S L R) := by
  apply feasible_of_local (S := S)
  · exact hl.congr (fun _ h => (merge_left h).symm)
  · apply hr.congr
    intro e h
    by_cases hh : Visible G S e
    · rw [merge_left hh,ha e (visible_both hh h)]
    exact (merge_right hh).symm
  · exact le_trans (Nat.add_le_add_left (card_le_card inter_subset_left) _) hb

end MAP.Weighted
