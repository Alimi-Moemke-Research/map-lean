/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.AttachmentArcs
public import MAP.AttachmentRatio

/-!
# Feasibility of the reduced graph, and the projected comparison

All edges of this graph are already present, after the purchases and
reductions of the integral construction. Labels retain their direction
as an index only. The network itself is undirected.
-/

@[expose] public section
namespace MAP.Attachment.Reduced

open Finset Cslib.Multigraph Cslib.WeightedCut

abbrev Vertex (k : ℕ) := Fin (3*k+2)
abbrev Edge (k : ℕ) (s : ℕ → Choice) :=
  {e : Vertex k × Vertex k // Arc k s e.1.val e.2.val}

noncomputable instance edgeFintype (k : ℕ) (s : ℕ → Choice) : Fintype (Edge k s) := by
  classical
  unfold Edge
  infer_instance

def network (k : ℕ) (s : ℕ → Choice) : Network (Vertex k) (Edge k s) Empty where
  free e := s(e.val.1,e.val.2)
  free_loopless e := by
    rw [Sym2.mk_isDiag_iff]
    exact ne_of_lt (Fin.lt_def.mpr (increasing e.property).1)
  paid := Empty.elim
  paid_loopless e := Empty.elim e

variable {k : ℕ} {s : ℕ → Choice}

def arcEdge {a b : ℕ} (h : Arc k s a b) : Edge k s :=
  ⟨(⟨a,by have := increasing h; omega⟩,⟨b,by have := increasing h; omega⟩), h⟩

def shade (S : Finset (Vertex k)) (i : ℕ) : Bool :=
  if h : i < 3*k+2 then decide ((⟨i,h⟩ : Vertex k) ∈ S) else false

theorem shade_iff (S : Finset (Vertex k)) (i : Vertex k) :
    shade S i.val = true ↔ i ∈ S := by
  simp [shade,i.isLt]

theorem crossing {S : Finset (Vertex k)} {a b : ℕ} (h : Arc k s a b)
    (hc : shade S a ≠ shade S b) :
    arcEdge h ∈ edgeCut (network k s).free S := by
  let e := arcEdge h
  have hh : ¬ (e.val.1 ∈ S ↔ e.val.2 ∈ S) := by
    rw [← shade_iff,← shade_iff]
    exact fun h => hc (Bool.eq_iff_iff.mpr h)
  rw [mem_edgeCut]
  by_cases ha : e.val.1 ∈ S
  · have hb : e.val.2 ∉ S := fun h => hh (iff_of_true ha h)
    exact ⟨_,ha,_,mem_compl.mpr hb,rfl⟩
  · have hb : e.val.2 ∈ S := of_not_not fun h => hh (iff_of_false ha h)
    exact ⟨_,hb,_,mem_compl.mpr ha,Sym2.eq_swap⟩

theorem feasible (hk : 2 ≤ k) (s : ℕ → Choice) :
    (network k s).Feasible ∅ := by
  intro S hs
  have hh : ∃ i ≤ 3*k+1, shade S i ≠ shade S 0 := by
    obtain ⟨x,hx⟩ := hs.1
    by_contra hb
    push Not at hb
    apply hs.2
    exact eq_univ_of_forall fun i => (shade_iff S i).mp (by
      rw [hb i.val (by omega),← hb x.val (by omega)]
      exact (shade_iff S x).mpr hx)
  obtain ⟨a,b,c,d,ha,hc,hab,hcd,hne⟩ := two_crossings hk s _ hh
  have h : arcEdge ha ≠ arcEdge hc := by
    intro he
    have hl := congrArg (fun e : Edge k s => e.val.1.val) he
    have hr := congrArg (fun e : Edge k s => e.val.2.val) he
    exact hne.elim (fun h => h hl) (fun h => h hr)
  have he : ({arcEdge ha,arcEdge hc} : Finset _) ⊆ edgeCut (network k s).free S :=
    insert_subset (crossing ha hab) (singleton_subset_iff.mpr (crossing hc hcd))
  have hm := card_le_card he
  rw [card_pair h] at hm
  exact hm.trans (Nat.le_add_right ..)

end MAP.Attachment.Reduced
