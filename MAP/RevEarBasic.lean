/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.OddEar

/-!
# Ordinary ear decompositions with a count of the even ears

An ear starts and ends in the old set, and its internal vertices are
distinct and new. The endpoints may coincide. Thus the closed ear
`a,x,a` may use the two copies of an edge in the doubled graph. Only
the adjacencies matter. Unused edges can always be added as one-edge
ears and do not affect the count.
-/

@[expose] public section
namespace MAP.RevEar

open Finset
open MAP.Matching Cslib.Combinatorics.HamiltonianAndGallai

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {r : V}
    {S D : Finset V} {n : ℕ}

/-- The second index counts ears of even edge length, equivalently ears
with an odd number of internal vertices. -/
inductive Decomp (G : SimpleGraph V) (r : V) : Finset V → ℕ → Prop
  | start : Decomp G r {r} 0
  | add {S : Finset V} {n : ℕ} {a b : V} {L : List V}
      (old : Decomp G r S n) (ha : a ∈ S) (hb : b ∈ S)
      (path : (a :: (L ++ [b])).IsChain G.Adj)
      (fresh : Disjoint S L.toFinset) (distinct : L.Nodup) :
      Decomp G r (S ∪ L.toFinset) (n + L.length % 2)

theorem Decomp.root_mem (h : Decomp G r S n) : r ∈ S := by
  induction h with
  | start => exact mem_singleton_self _
  | add _ _ _ _ _ _ ih => exact mem_union_left _ ih

/-- The left summand contains the originals and the right summand has
room for one copy of each original. -/
def project : V ⊕ V → V := Sum.elim id id

/-- Distinct representatives are adjacent exactly when their originals
are equal or adjacent. The actual expansion is an induced subgraph. -/
def graph (G : SimpleGraph V) : SimpleGraph (V ⊕ V) where
  Adj u v := u ≠ v ∧ (project u = project v ∨ G.Adj (project u) (project v))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp Eq.symm SimpleGraph.Adj.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance graphDecidable (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (graph G).Adj := by
  intro u v
  unfold graph
  dsimp only
  infer_instance

abbrev orig : V ↪ V ⊕ V := Function.Embedding.inl

omit [DecidableEq V] in
theorem orig_adj {x y : V} (h : G.Adj x y) : (graph G).Adj (orig x) (orig y) :=
  ⟨fun e => h.ne (Sum.inl.inj e), Or.inr h⟩

omit [DecidableEq V] in
theorem orig_chain {a b : V} {L : List V} (hp : (a :: (L ++ [b])).IsChain G.Adj) :
    (orig a :: (L.map orig ++ [orig b])).IsChain (graph G).Adj := by
  have h : ((a :: (L ++ [b])).map orig).IsChain (graph G).Adj :=
    (List.isChain_map _).mpr (hp.imp (fun _ _ e => orig_adj e))
  simpa only [List.map_cons, List.map_append, List.map_nil] using h

/-- The chosen additional representatives are precisely the right-hand
copies of the vertices of D. -/
def Critical [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (S D : Finset V) : Prop :=
  IsFactorCritical ((graph G).induce (↑(S.disjSum D) : Set (V ⊕ V)))

private theorem fresh_orig {L : List V} (hf : Disjoint S L.toFinset) (D : Finset V) :
    Disjoint (S.disjSum D) (L.map orig).toFinset := by
  refine disjoint_right.mpr ?_
  intro w hw h
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
  exact disjoint_left.mp hf (inl_mem_disjSum.mp h) (List.mem_toFinset.mpr hx)

private theorem add_orig (S D : Finset V) (L : List V) :
    S.disjSum D ∪ (L.map orig).toFinset = (S ∪ L.toFinset).disjSum D := by
  ext w
  cases w <;> simp [orig, List.mem_map]

variable [Fintype V] [DecidableRel G.Adj]

/-- Inserting the first internal vertex's twin before the vertex itself
turns the even ear into an odd ear, including in the case of two edges. -/
private theorem Critical.pad {a b x : V} {l : List V}
    (hc : Critical G S D) (ha : a ∈ S) (hb : b ∈ S)
    (hp : (a :: ((x :: l) ++ [b])).IsChain G.Adj)
    (hf : Disjoint S (x :: l).toFinset) (hn : (x :: l).Nodup)
    (ho : ¬ Even (x :: l).length) (hx : x ∉ D) :
    Critical G (S ∪ (x :: l).toFinset) (insert x D) := by
  let L := (x :: l).map orig
  have hp' : (orig a :: Sum.inr x :: (L ++ [orig b])).IsChain (graph G).Adj := by
    have hax := (List.isChain_cons_cons.mp hp).1
    exact List.isChain_cons_cons.mpr ⟨⟨by simp [orig], .inr hax⟩,
      List.isChain_cons_cons.mpr ⟨⟨by simp [orig], .inl rfl⟩,
        (List.isChain_cons_cons.mp (orig_chain hp)).2⟩⟩
  have hd : Disjoint (S.disjSum D) (Sum.inr x :: L).toFinset := by
    rw [List.toFinset_cons]
    exact disjoint_insert_right.mpr ⟨fun h => hx (inr_mem_disjSum.mp h),fresh_orig hf D⟩
  have hn' : (Sum.inr x :: L).Nodup :=
    List.nodup_cons.mpr ⟨by simp [L,orig],hn.map orig.injective⟩
  have he : Even (Sum.inr x :: L).length := by
    simp only [L,Nat.even_iff,List.length_cons,List.length_map] at ho ⊢
    omega
  have h := factorCritical_add_odd_ear (L := Sum.inr x :: L) hc (inl_mem_disjSum.mpr ha)
    (inl_mem_disjSum.mpr hb) hp' hd hn' he
  have eq : S.disjSum D ∪ (Sum.inr x :: L).toFinset =
      (S ∪ (x :: l).toFinset).disjSum (insert x D) := by
    rw [List.toFinset_cons, union_insert, show L = (x :: l).map orig from rfl, add_orig]
    ext w
    cases w <;> simp
  rw [eq] at h
  exact h

/-- One new representative for each even ear suffices. No vertex is
copied twice and the initial vertex is never copied. -/
theorem Decomp.critical (h : Decomp G r S n) :
    ∃ D : Finset V, D ⊆ S ∧ r ∉ D ∧ D.card = n ∧ Critical G S D := by
  induction h with
  | start =>
    refine ⟨∅,empty_subset _,notMem_empty _,rfl,?_⟩
    have he : ({r} : Finset V).disjSum (∅ : Finset V) = {Sum.inl r} := by
      ext w
      cases w <;> simp
    unfold Critical
    rw [he]
    refine (factorCritical_induce_iff _ _).mpr ⟨⟨_,mem_singleton_self _⟩,?_⟩
    intro v hv
    obtain rfl := mem_singleton.mp hv
    exact ⟨∅,⟨empty_subset _,fun _ h => (notMem_empty _ h).elim⟩,by simp [matchedFinset]⟩
  | @add S n a b L old ha hb hp hf hn ih =>
    obtain ⟨D,hD,hr,hd,hc⟩ := ih
    by_cases he : Even L.length
    · refine ⟨D,hD.trans subset_union_left,hr,by rw [Nat.even_iff.mp he, Nat.add_zero,hd],?_⟩
      have h := factorCritical_add_odd_ear hc (inl_mem_disjSum.mpr ha)
        (inl_mem_disjSum.mpr hb) (orig_chain hp) (fresh_orig hf D)
        (hn.map orig.injective) (by rwa [List.length_map])
      rw [add_orig] at h
      exact h
    · cases L with
      | nil => simp at he
      | cons x l =>
        have hx := disjoint_right.mp hf (show x ∈ (x :: l).toFinset by simp)
        have hxd : x ∉ D := fun h => hx (hD h)
        refine ⟨insert x D,insert_subset (mem_union_right _ (by simp))
          (hD.trans subset_union_left),?_,?_,hc.pad ha hb hp hf hn he hxd⟩
        · exact fun h => (mem_insert.mp h).elim (fun e => hx (e ▸ old.root_mem)) hr
        · rw [card_insert_of_notMem hxd,hd]
          rw [Nat.even_iff] at he
          omega

end MAP.RevEar
