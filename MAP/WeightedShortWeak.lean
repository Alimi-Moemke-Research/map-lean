/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.WeightedPairs
public import Mathlib.Combinatorics.SimpleGraph.Paths
import MAP.EvenCuts

/-!
# The graph induced by the weak vertices

The simple graph retains all vertices, leaving nonweak vertices isolated.
Parallel half-links give the same adjacency. Each weak vertex has only two
incident labels, so a triangle exhausts the neighbors of all its vertices.
After removing the edges of triangles, every remaining cycle is even
under the short odd cycle hypothesis.
-/

@[expose] public section
noncomputable section
namespace MAP.Weighted

open Finset Cslib.Multigraph MAP.EvenCuts

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : Network V F E)

def weakGraph : SimpleGraph V where
  Adj a b := Weak G a ∧ Weak G b ∧ ∃ e, G.paid e = s(a,b)
  symm := ⟨by rintro a b ⟨ha,hb,e,he⟩; exact ⟨hb,ha,e,he.trans Sym2.eq_swap⟩⟩
  loopless := ⟨by
    rintro a ⟨_,_,e,he⟩
    exact G.paid_loopless e (by rw [he,Sym2.mk_isDiag_iff])⟩

/-- No odd cycle of length at least five among the weak vertices. -/
def ShortWeak : Prop :=
  ∀ (v : V) (w : (weakGraph G).Walk v v), w.IsCycle → 5 ≤ w.length → Even w.length

namespace WeakSide

variable {G} {a b c d : V}

omit [DecidableEq E] in
theorem adj_iff :
    (weakGraph G).Adj a b ↔ Weak G a ∧ Weak G b ∧ ∃ e, G.paid e = s(a,b) := Iff.rfl

omit [DecidableEq E] in
theorem shared (ha : Weak G a) (hb : Weak G b) (hne : a ≠ b)
    {e : E} (he : e ∈ edgeCut G.paid {a}) (he' : e ∈ edgeCut G.paid {b}) :
    (weakGraph G).Adj a b := by
  obtain ⟨u,hu,v,hv,heq⟩ := mem_edgeCut.mp he
  rw [mem_singleton] at hu
  subst u
  rw [mem_cut_of_eq heq] at he'
  have hvb : v = b := by simpa [hne] using he'
  exact adj_iff.mpr ⟨ha,hb,e,by rwa [← hvb]⟩

omit [Fintype F] [DecidableEq E] in
theorem incident {e : E} (hne : a ≠ b) (he : G.paid e = s(a,b)) :
    e ∈ edgeCut G.paid {a} ∧ e ∈ edgeCut G.paid {b} := by
  simp [mem_cut_of_eq he,hne,Ne.symm hne]

/-- At a weak vertex, two distinct neighbors account for both labels. -/
theorem labels (hab : (weakGraph G).Adj a b) (hac : (weakGraph G).Adj a c)
    (hne : b ≠ c) :
    ∃ e f, G.paid e = s(a,b) ∧ G.paid f = s(a,c) ∧ edgeCut G.paid {a} = {e,f} := by
  obtain ⟨ha,_,e,he⟩ := adj_iff.mp hab
  obtain ⟨_,_,f,hf⟩ := adj_iff.mp hac
  have hef : e ≠ f := by
    rintro rfl
    rcases Sym2.eq_iff.mp (he.symm.trans hf) with h|h
    · exact hne h.2
    exact hac.ne h.1
  refine ⟨e,f,he,hf,Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
  · exact insert_subset_iff.mpr ⟨(incident hab.ne he).1,
      singleton_subset_iff.mpr (incident hac.ne hf).1⟩
  rw [ha.2,card_pair hef]

theorem neighbors (hab : (weakGraph G).Adj a b) (hac : (weakGraph G).Adj a c)
    (hne : b ≠ c) (had : (weakGraph G).Adj a d) : d = b ∨ d = c := by
  obtain ⟨e,f,he,hf,hpair⟩ := labels hab hac hne
  obtain ⟨_,_,g,hg⟩ := adj_iff.mp had
  have hh := (incident had.ne hg).1
  rw [hpair,mem_insert,mem_singleton] at hh
  rcases hh with rfl|rfl
  · left
    exact (Sym2.eq_iff.mp (hg.symm.trans he)).elim And.right
      (fun h => (hab.ne h.1).elim)
  right
  exact (Sym2.eq_iff.mp (hg.symm.trans hf)).elim And.right
    (fun h => (hac.ne h.1).elim)

def remainder (H : SimpleGraph V) : SimpleGraph V where
  Adj a b := H.Adj a b ∧ ¬ ∃ c, H.Adj a c ∧ H.Adj b c
  symm := ⟨by
    rintro a b ⟨h,hn⟩
    refine ⟨h.symm,?_⟩
    rintro ⟨c,hb,ha⟩
    exact hn ⟨c,ha,hb⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem rem_iff {H : SimpleGraph V} :
    (remainder H).Adj a b ↔ H.Adj a b ∧ ¬ ∃ c, H.Adj a c ∧ H.Adj b c := Iff.rfl

theorem isolated (hab : (weakGraph G).Adj a b) (hac : (weakGraph G).Adj a c)
    (hbc : (weakGraph G).Adj b c) : ¬ (remainder (weakGraph G)).Adj a d := by
  intro h
  obtain ⟨had,hn⟩ := rem_iff.mp h
  rcases neighbors hab hac hbc.ne had with rfl|rfl
  · exact hn ⟨c,hac,hbc⟩
  exact hn ⟨b,hab,hbc.symm⟩

omit [DecidableEq E] in
theorem rem_even (hg : ShortWeak G) (v : V) (w : (remainder (weakGraph G)).Walk v v)
    (hc : w.IsCycle) : Even w.length := by
  by_cases h : 5 ≤ w.length
  · have hs : remainder (weakGraph G) ≤ weakGraph G := fun _ _ h => (rem_iff.mp h).1
    have hh := hg v (w.mapLe hs) (hc.mapLe hs) (by rwa [SimpleGraph.Walk.length_mapLe])
    rwa [SimpleGraph.Walk.length_mapLe] at hh
  have h3 := (SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mp hc).2
  rw [Nat.even_iff]
  by_contra hn
  have hlen : w.length = 3 := by omega
  have hab := w.adj_getVert_succ (i := 0) (by omega)
  have hbc := w.adj_getVert_succ (i := 1) (by omega)
  have hca := w.adj_getVert_succ (i := 2) (by omega)
  have he : w.getVert 3 = w.getVert 0 := by rw [← hlen,w.getVert_length,w.getVert_zero]
  rw [show 2 + 1 = 3 from rfl,he] at hca
  exact (rem_iff.mp hab).2 ⟨w.getVert 2,(rem_iff.mp hca).1.symm,(rem_iff.mp hbc).1⟩

end WeakSide
end MAP.Weighted
