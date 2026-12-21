/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.OddEar

/-!
# Splitting the internal vertices of an ear at marked vertices

The marked vertices represent copies of the contracted vertex in Lemma 5.1.
Use the ordinary list split, retaining empty lists between adjacent marks.
-/

@[expose] public section
namespace MAP.Matching

variable {V : Type*} (p : V → Bool) {L K : List V}

/-- Induction at the first marked vertex, retaining the possibly empty
prefix that precedes it. -/
theorem split_induction {motive : List V → Prop}
    (single : ∀ l, (∀ v ∈ l, p v = false) → motive l)
    (more : ∀ l x t, (∀ v ∈ l, p v = false) → p x = true → motive t →
      motive (l ++ x :: t)) (L : List V) : motive L := by
  have aux (r l : List V) (hl : ∀ v ∈ l, p v = false) : motive (l ++ r) := by
    induction r generalizing l with
    | nil => simpa using single l hl
    | cons x t ih =>
      cases hx : p x with
      | false =>
        have h : ∀ v ∈ l ++ [x], p v = false := by
          intro v hv
          rcases List.mem_append.mp hv with h | h
          · exact hl v h
          · exact (List.mem_singleton.mp h).symm ▸ hx
        simpa using ih (l ++ [x]) h
      | true => exact more l x t hl hx (by simpa using ih [] (by simp))
  simpa using aux L [] (by simp)

/-- The outside vertices are retained in their original order. -/
theorem split_runs_flatten (L : List V) :
    (L.splitOnP p).flatten = L.filter (fun v => !p v) := by
  induction L using split_induction p with
  | single l h =>
    rw [List.splitOnP_eq_singleton h]
    simp [List.filter_eq_self.mpr (show ∀ x ∈ l, (!p x) = true by simpa using h)]
  | more l x t h hx ih =>
    rw [List.splitOnP_append_cons_of_forall_mem h x hx, List.flatten_cons, ih,
      List.filter_append]
    simp [hx,List.filter_eq_self.mpr (show ∀ x ∈ l, (!p x) = true by simpa using h)]

theorem split_runs_length (L : List V) :
    (L.splitOnP p).length = (L.filter p).length + 1 := by
  induction L using split_induction p with
  | single l h =>
    have h' : l.filter p = [] := List.filter_eq_nil_iff.mpr (by simpa using h)
    simp [List.splitOnP_eq_singleton h,h']
  | more l x t h hx ih =>
    have h' : l.filter p = [] := List.filter_eq_nil_iff.mpr (by simpa using h)
    rw [List.splitOnP_append_cons_of_forall_mem h x hx, List.filter_append]
    simp [h',hx,ih]

theorem split_runs_accounting (L : List V) :
    (L.splitOnP p).flatten.length + (L.filter p).length = L.length := by
  rw [split_runs_flatten]
  induction L with
  | nil => rfl
  | cons x t ih => cases hx : p x <;> simp [hx] <;> omega

theorem split_runs_nodup (hn : L.Nodup) : (L.splitOnP p).flatten.Nodup := by
  rw [split_runs_flatten]
  exact hn.filter _

theorem split_runs_fresh [DecidableEq V] {S : Finset V} (hd : Disjoint S L.toFinset) :
    Disjoint S (L.splitOnP p).flatten.toFinset := by
  rw [split_runs_flatten]
  exact hd.mono_right fun _ h => List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp h)).1

theorem split_run_mem (hK : K ∈ L.splitOnP p) {v : V} (hv : v ∈ K) :
    v ∈ L ∧ p v = false := by
  have h : v ∈ (L.splitOnP p).flatten := List.mem_flatten.mpr ⟨K,hK,hv⟩
  simpa [split_runs_flatten] using h

/-- At most one new twin per marked internal vertex suffices for padding. -/
theorem split_runs_budget (he : Even L.length) :
    (L.splitOnP p).countP (fun K => K.length % 2 == 1) ≤ (L.filter p).length :=
  odd_run_budget _ _ (split_runs_length p L) (by rwa [split_runs_accounting])

/-- Each run is a contiguous interval whose two bounding vertices are
either the original endpoints or marked vertices. If neither bound is
marked, there was no split. This includes the empty intervals. -/
theorem split_run_interval (a b : V) (hK : K ∈ L.splitOnP p) :
    ∃ u v, (u = a ∨ p u = true) ∧ (v = b ∨ p v = true) ∧
      List.IsInfix (u :: (K ++ [v])) (a :: (L ++ [b])) ∧
      (p u = true ∨ p v = true ∨ K = L) := by
  induction L using split_induction p generalizing a with
  | single l h =>
    rw [List.splitOnP_eq_singleton h,List.mem_singleton] at hK
    subst K
    exact ⟨a,b,.inl rfl,.inl rfl,⟨[],[],by simp⟩,.inr (.inr rfl)⟩
  | more l x t h hx ih =>
    rw [List.splitOnP_append_cons_of_forall_mem h x hx,List.mem_cons] at hK
    rcases hK with rfl | hK
    · exact ⟨a,x,.inl rfl,.inr hx,⟨[],t ++ [b],by simp⟩,.inr (.inl hx)⟩
    · obtain ⟨u,v,hu,hv,hi,_⟩ := ih x hK
      have hpu := hu.elim (fun h => h.symm ▸ hx) id
      have hs : List.IsInfix (x :: (t ++ [b])) (a :: ((l ++ x :: t) ++ [b])) :=
        ⟨a :: l,[],by simp⟩
      exact ⟨u,v,.inr hpu,hv,hi.trans hs,.inl hpu⟩

/-- Both attachments are old or marked. Since the original ear has
an even number of internal vertices, an odd run borders a marked vertex. -/
theorem split_run_attached {G : SimpleGraph V} {S : Finset V} {a b : V}
    (ha : a ∈ S) (hb : b ∈ S) (hpath : (a :: (L ++ [b])).IsChain G.Adj)
    (he : Even L.length) (hK : K ∈ L.splitOnP p) :
    ∃ u v, (u ∈ S ∨ p u = true) ∧ (v ∈ S ∨ p v = true) ∧
      (u :: (K ++ [v])).IsChain G.Adj ∧ (¬ Even K.length → p u = true ∨ p v = true) := by
  obtain ⟨u,v,hu,hv,hi,hm⟩ := split_run_interval p a b hK
  refine ⟨u,v,hu.imp (fun (h : u = a) => h.symm ▸ ha) id,
    hv.imp (fun (h : v = b) => h.symm ▸ hb) id,
    hpath.infix hi,?_⟩
  intro ho
  exact hm.imp id (fun h => h.resolve_right fun heq => ho (heq.symm ▸ he))

/-- The outside vertices and the split positions partition the internal
vertices of the original ear. -/
theorem split_runs_partition [DecidableEq V] (L : List V) :
    Disjoint (L.splitOnP p).flatten.toFinset (L.filter p).toFinset ∧
    (L.splitOnP p).flatten.toFinset ∪ (L.filter p).toFinset = L.toFinset := by
  rw [split_runs_flatten]
  constructor
  · refine Finset.disjoint_left.mpr ?_
    intro v hs ht
    have hu := (List.mem_filter.mp (List.mem_toFinset.mp hs)).2
    have hm := (List.mem_filter.mp (List.mem_toFinset.mp ht)).2
    simp [hm] at hu
  · ext v
    cases hv : p v <;> simp [hv]

/-- With distinct internal vertices, charge each odd run to a different
marked vertex of the ear. -/
theorem split_runs_budget_card [DecidableEq V] (hn : L.Nodup) (he : Even L.length) :
    (L.splitOnP p).countP (fun K => K.length % 2 == 1) ≤
      (L.toFinset.filter fun x => p x = true).card := by
  rw [← List.toFinset_filter, List.toFinset_card_of_nodup (hn.filter p)]
  exact split_runs_budget p he

end MAP.Matching
