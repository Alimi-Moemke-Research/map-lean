/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Induced
public import MAP.Assembly
public import Mathlib.Data.List.Chain

/-!
# Adding an odd ear

The two attachment vertices belong to the old set. Only the internal
vertices must be distinct and new. The first ear can therefore close
at a single old vertex.
-/

@[expose] public section
namespace MAP.Matching

open Finset SimpleGraph
open Cslib.Combinatorics.HamiltonianAndGallai

variable {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {S T : Finset V} {a b : V} {L : List V}

/-- A matching whose covered vertices are exactly the indicated set. -/
def Matchable (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Prop :=
  ∃ M, IsEdgeMatching G M ∧ matchedFinset M = S

theorem Matchable.union (hs : Matchable G S) (ht : Matchable G T) (hd : Disjoint S T) :
    Matchable G (S ∪ T) := by
  obtain ⟨M,hm,rfl⟩ := hs
  obtain ⟨N,hn,rfl⟩ := ht
  exact ⟨M ∪ N, matching_union hm hn hd, covered_union M N⟩

theorem matchable_pair (hab : G.Adj a b) : Matchable G {a,b} := by
  refine ⟨{s(a,b)}, ⟨singleton_subset_iff.mpr (G.mem_edgeFinset.mpr hab),?_⟩,?_⟩
  · intro e he f hf hne
    exact (hne ((mem_singleton.mp he).trans (mem_singleton.mp hf).symm)).elim
  · ext v
    simp [matchedFinset,Sym2.mem_iff]

/-- Pair successive vertices of a chain with an even number of vertices. -/
theorem matchable_even_chain (hL : L.IsChain G.Adj) (hn : L.Nodup) (he : Even L.length) :
    Matchable G L.toFinset := by
  induction L using List.twoStepInduction with
  | nil =>
    exact ⟨∅,⟨empty_subset _,fun _ h => (notMem_empty _ h).elim⟩,by simp [matchedFinset]⟩
  | singleton x => simp [Nat.even_iff] at he
  | cons_cons x y l ih _ =>
    obtain ⟨hx,hy,hnd⟩ := (show x ∉ y :: l ∧ y ∉ l ∧ l.Nodup by simpa only [List.nodup_cons] using hn)
    obtain ⟨hxy,ht⟩ := List.isChain_cons_cons.mp hL
    have hl := ih (List.isChain_cons.mp ht).2 hnd (by
      simp only [Nat.even_iff, List.length_cons] at he ⊢
      omega)
    have hd : Disjoint ({x,y} : Finset V) l.toFinset := by
      have hx' : x ∉ l := fun h => hx (List.mem_cons_of_mem _ h)
      simp [disjoint_insert_left,hx',hy]
    simpa using (matchable_pair hxy).union hl hd

/-- An odd side of an ear consumes one attachment vertex of the old set.
Factor-criticality matches the other old vertices internally. -/
theorem matchable_attach (hs : IsFactorCritical (G.induce (S : Set V)))
    (ha : a ∈ S) (hd : Disjoint S T) (ht : Matchable G (insert a T)) :
    Matchable G (S ∪ T) := by
  have hm : Matchable G (S.erase a) := ((factorCritical_induce_iff G S).mp hs).2 _ ha
  have hdis : Disjoint (S.erase a) (insert a T) :=
    disjoint_insert_right.mpr ⟨notMem_erase _ _, hd.mono_left (erase_subset _ _)⟩
  have hu := hm.union ht hdis
  rwa [erase_union_of_mem (mem_insert_self _ _), union_insert, insert_eq_of_mem
    (mem_union_left _ ha)] at hu

/-- The extension step of Lemma 5.1. The endpoints may coincide, and
the list of internal vertices may be empty. -/
theorem factorCritical_add_odd_ear
    (hs : IsFactorCritical (G.induce (S : Set V))) (ha : a ∈ S) (hb : b ∈ S)
    (hpath : (a :: (L ++ [b])).IsChain G.Adj)
    (hnew : Disjoint S L.toFinset) (hn : L.Nodup) (he : Even L.length) :
    IsFactorCritical (G.induce (↑(S ∪ L.toFinset : Finset V) : Set V)) := by
  refine (factorCritical_induce_iff G _).mpr ⟨⟨a,mem_union_left _ ha⟩,?_⟩
  intro x hx
  change Matchable G ((S ∪ L.toFinset).erase x)
  rw [erase_union_distrib]
  rcases mem_union.mp hx with hx | hx
  · -- Delete an old vertex and pair all internal vertices in order.
    have hxL := disjoint_left.mp hnew hx
    rw [erase_eq_of_notMem hxL]
    have hm : Matchable G (S.erase x) := ((factorCritical_induce_iff G S).mp hs).2 _ hx
    have hl := matchable_even_chain (List.isChain_cons.mp hpath).2.left_of_append hn he
    exact hm.union hl (hnew.mono_left (erase_subset _ _))
  · -- The two internal lists on either side of x have opposite parity.
    have hxS := disjoint_right.mp hnew hx
    rw [erase_eq_of_notMem hxS]
    obtain ⟨p,q,rfl⟩ := List.append_of_mem (List.mem_toFinset.mp hx)
    obtain ⟨hp,hq,hdis⟩ := List.nodup_append.mp hn
    obtain ⟨hxq,hq⟩ := List.nodup_cons.mp hq
    have hxp : x ∉ p := fun h => hdis _ h x (by simp) rfl
    have hpq : Disjoint p.toFinset q.toFinset := by
      refine disjoint_left.mpr fun y hyp hyq => ?_
      exact hdis _ (List.mem_toFinset.mp hyp) y
        (List.mem_cons_of_mem _ (List.mem_toFinset.mp hyq)) rfl
    rw [List.toFinset_append,List.toFinset_cons] at hnew ⊢
    obtain ⟨hsp,hsq⟩ := disjoint_union_right.mp hnew
    have hsq' := (disjoint_insert_right.mp hsq).2
    rw [erase_union_distrib,erase_eq_of_notMem (by simpa using hxp : x ∉ p.toFinset),
      erase_insert (by simpa using hxq : x ∉ q.toFinset)]
    have path : ((a :: p) ++ x :: (q ++ [b])).IsChain G.Adj := by
      simpa only [List.append_assoc,List.cons_append] using hpath
    have left := path.left_of_append
    have right := (List.isChain_cons.mp path.right_of_append).2
    simp only [Nat.even_iff,List.length_append,List.length_cons] at he
    by_cases h : Even p.length
    · -- The right side needs b.
      have hbq : b ∉ q := fun h' => disjoint_left.mp hsq' hb (List.mem_toFinset.mpr h')
      have hqb : (q ++ [b]).Nodup := by
        simp only [List.nodup_append, hq, List.nodup_singleton, true_and]
        intro y hy z hz heq
        exact hbq ((heq.trans (List.mem_singleton.mp hz)) ▸ hy)
      have hqb' : Even (q ++ [b]).length := by
        simp only [Nat.even_iff,List.length_append,List.length_singleton] at h ⊢
        omega
      have hright : Matchable G (insert b q.toFinset) := by
        simpa [union_comm] using matchable_even_chain right hqb hqb'
      have hleft := matchable_even_chain (List.isChain_cons.mp left).2 hp h
      rw [union_comm p.toFinset,← union_assoc]
      exact (matchable_attach hs hb hsq' hright).union hleft
        (disjoint_union_left.mpr ⟨hsp,hpq.symm⟩)
    · -- The left side needs a.
      have hap : a ∉ p := fun h' => disjoint_left.mp hsp ha (List.mem_toFinset.mpr h')
      have hleft : Matchable G (insert a p.toFinset) := by
        rw [← List.toFinset_cons]
        refine matchable_even_chain left (List.nodup_cons.mpr ⟨hap,hp⟩) ?_
        simp only [Nat.even_iff,List.length_cons] at h ⊢
        omega
      have hright := matchable_even_chain right.left_of_append hq (by
        simp only [Nat.even_iff] at h ⊢
        omega)
      rw [← union_assoc]
      exact (matchable_attach hs ha hsp hleft).union hright
        (disjoint_union_left.mpr ⟨hsq',hpq⟩)

/-- If the original internal list has even length and we split it at
t copies, the t+1 outside runs cannot all be odd. Empty runs count. -/
theorem odd_run_budget {α : Type*} (runs : List (List α)) (t : ℕ)
    (hlen : runs.length = t + 1) (he : Even (runs.flatten.length + t)) :
    runs.countP (fun L => L.length % 2 == 1) ≤ t := by
  let odd : List α → Bool := fun L => L.length % 2 == 1
  have parity (ls : List (List α)) : ls.countP odd % 2 = ls.flatten.length % 2 := by
    induction ls with
    | nil => rfl
    | cons l ls ih =>
      rw [List.countP_cons, List.flatten_cons, List.length_append]
      simp only [odd, beq_iff_eq] at *
      split <;> omega
  rw [Nat.even_iff] at he
  have hle : runs.countP odd ≤ runs.length := List.countP_le_length
  have hp := parity runs
  change runs.countP odd ≤ t
  omega

omit [Fintype V] [DecidableRel G.Adj] in
/-- Prepending a fresh twin of the left attachment turns an odd run into
an even internal list. Reverse a run first if its split is on the right. -/
theorem pad_odd_run {z : V}
    (hpath : (a :: (L ++ [b])).IsChain G.Adj)
    (ho : ¬ Even L.length) (hnew : Disjoint S L.toFinset) (hn : L.Nodup)
    (hz : z ∉ S) (hzL : z ∉ L) (haz : G.Adj a z)
    (htwin : ∀ v ∈ L, G.Adj a v → G.Adj z v) :
    (a :: z :: (L ++ [b])).IsChain G.Adj ∧ Disjoint S (z :: L).toFinset ∧
      (z :: L).Nodup ∧ Even (z :: L).length := by
  refine ⟨List.isChain_cons_cons.mpr ⟨haz,?_⟩, ?_, List.nodup_cons.mpr ⟨hzL,hn⟩,?_⟩
  · cases L with
    | nil => simp at ho
    | cons x xs =>
      obtain ⟨hax,ht⟩ := List.isChain_cons_cons.mp hpath
      exact List.isChain_cons_cons.mpr ⟨htwin x (by simp) hax,ht⟩
  · rw [List.toFinset_cons]
    exact disjoint_insert_right.mpr ⟨hz,hnew⟩
  · simp only [Nat.even_iff,List.length_cons] at ho ⊢
    omega

/-- Cover a sequence of prepared runs, each with both attachments
already in the old set. Empty runs require no adjacency. -/
theorem factorCritical_add_runs {runs : List (List V)}
    (hs : IsFactorCritical (G.induce (S : Set V)))
    (hnew : Disjoint S runs.flatten.toFinset) (hn : runs.flatten.Nodup)
    (hr : ∀ L ∈ runs, L ≠ [] → Even L.length ∧
      ∃ a ∈ S, ∃ b ∈ S, (a :: (L ++ [b])).IsChain G.Adj) :
    IsFactorCritical (G.induce (↑(S ∪ runs.flatten.toFinset : Finset V) : Set V)) := by
  induction runs with
  | nil =>
    rw [show S ∪ ([] : List (List V)).flatten.toFinset = S by simp]
    exact hs
  | cons L runs ih =>
    rw [List.flatten_cons,List.toFinset_append] at hnew ⊢
    obtain ⟨hSL,hSr⟩ := disjoint_union_right.mp hnew
    obtain ⟨hL,hnr,hdis⟩ := List.nodup_append.mp hn
    have old := ih hSr hnr (fun l hl => hr l (List.mem_cons_of_mem _ hl))
    by_cases h : L = []
    · rw [show S ∪ (L.toFinset ∪ runs.flatten.toFinset) = S ∪ runs.flatten.toFinset by simp [h]]
      exact old
    obtain ⟨he,a,ha,b,hb,hpath⟩ := hr L (by simp) h
    have hd : Disjoint runs.flatten.toFinset L.toFinset := by
      refine disjoint_left.mpr fun x hx hxL => ?_
      exact hdis _ (List.mem_toFinset.mp hxL) _ (List.mem_toFinset.mp hx) rfl
    rw [union_comm L.toFinset,← union_assoc]
    exact factorCritical_add_odd_ear old (mem_union_left _ ha) (mem_union_left _ hb)
      hpath (disjoint_union_left.mpr ⟨hSL,hd⟩) hL he

end MAP.Matching
