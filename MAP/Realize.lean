/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Endpoint
public import MAP.EarDecomposition

/-!
# Realizing alternating ears by distinct original labels

A pair is recorded by its inactive block and the side used to enter it.
The next link leaves on the opposite side. The two contacts are prescribed,
so only the links between consecutive pairs require choices.
-/

@[expose] public section
namespace MAP.Endpoint

variable {V F E : Type} (G : Network V F E) (A : Finset G.Block)
    [DecidableEq V] [DecidableEq F] [Fintype F]
    (hm : G.FreeMatching) (o : Orientation G) (S : Finset F)

/-- A suffix of a realized ear, from the current point to the root. -/
inductive Realized : Point G A → List (Inactive G A × Bool) → List E → Prop
  | last {p e} (h : Link G A hm o S p none e) :
      Realized p [] [e]
  | step {p b t e L es} (h : Link G A hm o S p (some (b,t)) e)
      (rest : Realized (some (b,!t)) L es) :
      Realized p ((b,t)::L) (e::es)

variable {G A hm o S} {p q : Point G A} {L : List (Inactive G A × Bool)}
    {es : List E}

theorem Realized.length (h : Realized G A hm o S p L es) : es.length = L.length + 1 := by
  induction h with
  | last _ => rfl
  | step _ _ ih => simp only [List.length_cons, ih]

/-- The two block tags are fixed by a label, irrespective of how a
flexible attachment was realized. Here we only need the first tag. -/
theorem Link.tag_cases {p' q' : Point G A} {e : E}
    (h : Link G A hm o S p q e) (h' : Link G A hm o S p' q' e) :
    tag G A p = tag G A p' ∨ tag G A p = tag G A q' := by
  obtain ⟨_,x,y,hxy,hx,_⟩ := h
  obtain ⟨_,x',y',hxy',hx',hy'⟩ := h'
  rcases Sym2.eq_iff.mp (hxy.symm.trans hxy') with ⟨rfl,_⟩ | ⟨rfl,_⟩
  · exact Or.inl (hx.1.trans hx'.1.symm)
  · exact Or.inr (hx.1.trans hy'.1.symm)

theorem Realized.has_link (h : Realized G A hm o S p L es) {e : E} (he : e ∈ es) :
    ∃ r s, Link G A hm o S r s e := by
  induction h with
  | last hl =>
    obtain rfl := List.mem_singleton.mp he
    exact ⟨_,_,hl⟩
  | step hl _ ih =>
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨_,_,hl⟩
    · exact ih he

/-- A realized label always touches an inactive block. -/
theorem Realized.touches_inactive (h : Realized G A hm o S p L es) {e : E}
    (he : e ∈ es) : ∃ v ∈ G.paid e, G.blockOf hm v ∉ A := by
  obtain ⟨r,s,hneq,x,y,hxy,hx,hy⟩ := h.has_link he
  by_cases hxA : G.blockOf hm x ∈ A
  · refine ⟨y,by rw [hxy]; simp,fun hyA => hneq ?_⟩
    rw [hx.1,hy.1,tag_project,tag_project,ite_eq_left hxA,ite_eq_left hyA]
  · exact ⟨x,by rw [hxy]; simp,hxA⟩

/-- No label bought on this ear was bought on an earlier ear. -/
theorem Realized.disjoint_old [DecidableEq E] (h : Realized G A hm o S p L es)
    {P : Finset E} (hP : ∀ e ∈ P, ∀ v ∈ G.paid e, G.blockOf hm v ∈ A) :
    Disjoint P es.toFinset := by
  refine Finset.disjoint_left.mpr fun e he he' => ?_
  obtain ⟨v,hv,hv'⟩ := h.touches_inactive (List.mem_toFinset.mp he')
  exact hv' (hP e he v hv)

/-- A consecutive pair of visits uses a link from the exit side of
the former block to the entry side of the latter. -/
def Follows (G : Network V F E) (A : Finset G.Block) (hm : G.FreeMatching)
    (o : Orientation G) (S : Finset F) (x y : Inactive G A × Bool) : Prop :=
  (graph G A hm o S).Adj (some (x.1,!x.2)) (some y)

/-- In a suffix, the only link that can have a root realization is the
prescribed final contact. All other incidences lie in blocks of this suffix. -/
private theorem realize_suffix {x : Inactive G A × Bool} {f : E}
    (hn : ((x :: L).map Prod.fst).Nodup)
    (hc : (x :: L).IsChain (Follows G A hm o S))
    (hf : Link G A hm o S
      (some (((x :: L).getLast (by simp)).1,!((x :: L).getLast (by simp)).2)) none f) :
    ∃ es : List E, Realized G A hm o S (some (x.1,!x.2)) L (es ++ [f]) ∧
      (es ++ [f]).Nodup ∧
      ∀ e ∈ es ++ [f], ∀ r s, Link G A hm o S r s e →
        (tag G A r = none ∧ e = f) ∨
          ∃ b ∈ (x :: L).map Prod.fst, tag G A r = some b.val := by
  induction L generalizing x with
  | nil =>
    refine ⟨[],.last hf,by simp,?_⟩
    intro e he r s h
    obtain rfl := List.mem_singleton.mp he
    rcases h.tag_cases hf with h' | h'
    · exact Or.inr ⟨x.1,by simp,h'⟩
    · exact Or.inl ⟨h',rfl⟩
  | cons y ys ih =>
    obtain ⟨hxy,htail⟩ := List.isChain_cons_cons.mp hc
    obtain ⟨hx,hny⟩ := List.nodup_cons.mp (show
      (x.1 :: (y :: ys).map Prod.fst).Nodup from hn)
    have hne : x.1 ≠ y.1 := by
      intro he
      apply hx
      rw [he]
      exact List.mem_cons_self
    have hex : ∃ e, Link G A hm o S (some (x.1,!x.2)) (some y) e := by
      rcases hxy.2 with he | h
      · exact False.elim (hne (Subtype.ext (Option.some.inj he)))
      · exact h
    obtain ⟨e,he⟩ := hex
    obtain ⟨es,hreal,hnd,hcases⟩ := ih hny htail hf
    refine ⟨e :: es,.step he hreal,List.nodup_cons.mpr ⟨?_,hnd⟩,?_⟩
    · intro hmem
      rcases hcases e hmem _ _ he with h | ⟨b,hb,hb'⟩
      · cases h.1
      · exact hx ((Subtype.ext (Option.some.inj hb') : x.1 = b).symm ▸ hb)
    · intro d hd r s h
      rcases List.mem_cons.mp hd with rfl | hmem
      · rcases h.tag_cases he with h' | h'
        · exact Or.inr ⟨x.1,by simp,h'⟩
        · exact Or.inr ⟨y.1,by simp,h'⟩
      · rcases hcases d hmem r s h with h' | ⟨b,hb,hb'⟩
        · exact Or.inl h'
        · exact Or.inr ⟨b,List.mem_cons_of_mem _ hb,hb'⟩

/-- Extract distinct original labels between the two prescribed contacts.
A single visited block needs two contacts and no internal link. -/
theorem realize_ear {x : Inactive G A × Bool} {e f : E}
    (hn : ((x :: L).map Prod.fst).Nodup)
    (hc : (x :: L).IsChain (Follows G A hm o S))
    (he : Link G A hm o S none (some x) e)
    (hf : Link G A hm o S
      (some (((x :: L).getLast (by simp)).1,!((x :: L).getLast (by simp)).2)) none f)
    (hne : e ≠ f) :
    ∃ es : List E, Realized G A hm o S none (x :: L) (e :: (es ++ [f])) ∧
      (e :: (es ++ [f])).Nodup := by
  obtain ⟨es,hreal,hnd,hcases⟩ := realize_suffix hn hc hf
  refine ⟨es,.step he hreal,List.nodup_cons.mpr ⟨?_,hnd⟩⟩
  intro hmem
  rcases hcases e hmem _ _ he with h | ⟨_,_,h⟩
  · exact hne h.2
  · cases h

/-- A realized label stays within the enlarged active set if the
incoming point and all visited blocks are there. -/
private theorem internal_link {B : Finset G.Block} {e : E}
    (h : Link G A hm o S p q e) (hA : A ⊆ B)
    (hp : ∀ b, tag G A p = some b → b ∈ B)
    (hq : ∀ b, tag G A q = some b → b ∈ B) :
    ∀ v ∈ G.paid e, G.blockOf hm v ∈ B := by
  have aux {x : V} {r : Point G A} (hx : Admits G A hm o S x r)
      (hr : ∀ b, tag G A r = some b → b ∈ B) : G.blockOf hm x ∈ B := by
    by_cases ha : G.blockOf hm x ∈ A
    · exact hA ha
    · apply hr
      rw [hx.1,tag_project,ite_eq_right ha]
  obtain ⟨_,x,y,hxy,hx,hy⟩ := h
  intro v hv
  rw [hxy, Sym2.mem_iff] at hv
  rcases hv with rfl | rfl
  · exact aux hx hp
  · exact aux hy hq

private theorem internal_suffix {B : Finset G.Block} (h : Realized G A hm o S p L es)
    (hA : A ⊆ B) (hp : ∀ b, tag G A p = some b → b ∈ B)
    (hL : ∀ x ∈ L, x.1.val ∈ B) :
    ∀ e ∈ es, ∀ v ∈ G.paid e, G.blockOf hm v ∈ B := by
  induction h with
  | last hl =>
    intro d hd
    obtain rfl := List.mem_singleton.mp hd
    exact internal_link hl hA hp (fun _ h => by cases h)
  | @step p b t e L es hl _ ih =>
    have hb : ∀ c, some b.val = some c → c ∈ B := by
      rintro c hc
      rw [← Option.some.inj hc]
      exact hL _ List.mem_cons_self
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hmem
    · exact internal_link hl hA hp hb
    · exact ih hb (fun x hx => hL x (List.mem_cons_of_mem _ hx)) d hmem

/-- All labels bought on the ear have both ends in the new active set. -/
theorem Realized.internal_new (h : Realized G A hm o S none L es) :
    ∀ e ∈ es, ∀ v ∈ G.paid e,
      G.blockOf hm v ∈ A ∪ (L.map fun x => x.1.val).toFinset := by
  refine internal_suffix h (Finset.subset_union_left) (fun _ h => by cases h) ?_
  exact fun x hx => Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩))

/-- Each visited inactive block joins the active set once. The ear
requires at most one more purchased label than there are new blocks. -/
theorem Realized.card_extension [DecidableEq E] (h : Realized G A hm o S none L es)
    (hb : (L.map Prod.fst).Nodup) (P : Finset E) :
    (P ∪ es.toFinset).card ≤ P.card + L.length + 1 ∧
      (A ∪ (L.map fun x => x.1.val).toFinset).card = A.card + L.length := by
  constructor
  · refine (Finset.card_union_le ..).trans ?_
    rw [Nat.add_assoc, ← h.length]
    exact Nat.add_le_add_left (List.toFinset_card_le _) _
  have hd : Disjoint A (L.map fun x => x.1.val).toFinset := by
    refine Finset.disjoint_left.mpr fun b hb h' => ?_
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h')
    exact x.1.property hb
  have hn : (L.map fun x => x.1.val).Nodup := by
    simpa only [List.map_map,Function.comp_def] using hb.map Subtype.val_injective
  rw [Finset.card_union_of_disjoint hd,List.toFinset_card_of_nodup hn,List.length_map]

/-- Expand a list of entry endpoints by inserting the corresponding exits. -/
def pairPath (G : Network V F E) (A : Finset G.Block) :
    List (Inactive G A × Bool) → List (Point G A)
  | [] => []
  | x :: xs => some x :: some (x.1,!x.2) :: pairPath G A xs

omit [DecidableEq V] [DecidableEq F] [Fintype F] in
theorem mem_pairPath {b : Inactive G A} {t : Bool} :
    some (b,t) ∈ pairPath G A L ↔ b ∈ L.map Prod.fst := by
  induction L with
  | nil => simp [pairPath]
  | cons x xs ih =>
    obtain ⟨c,u⟩ := x
    cases t <;> cases u <;> simp [pairPath, ih]

omit [DecidableEq V] [DecidableEq F] [Fintype F] in
theorem pairPath_nodup (hn : (pairPath G A L).Nodup) : (L.map Prod.fst).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [pairPath, List.nodup_cons] at hn
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun h => hn.1 (List.mem_cons_of_mem _ ?_),ih (List.nodup_cons.mp hn.2).2⟩
    exact (mem_pairPath (t := x.2)).mpr h

theorem pairPath_chain (hc : (pairPath G A L).IsChain (graph G A hm o S).Adj) :
    L.IsChain (Follows G A hm o S) := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [pairPath] at hc
    have ht := (List.isChain_cons_cons.mp hc).2
    have htail := ih (List.isChain_cons.mp ht).2
    cases xs with
    | nil => simp
    | cons y ys =>
      rw [pairPath] at ht
      exact List.isChain_cons_cons.mpr ⟨(List.isChain_cons_cons.mp ht).1,htail⟩

omit [DecidableEq V] [DecidableEq F] [Fintype F] in
theorem pairPath_last (x : Inactive G A × Bool) :
    (pairPath G A (x :: L)).getLast (by simp [pairPath]) =
      some (((x :: L).getLast (by simp)).1,!((x :: L).getLast (by simp)).2) := by
  induction L generalizing x with
  | nil => rfl
  | cons y ys ih => exact ih y

open MAP.Matching Cslib.Combinatorics.HamiltonianAndGallai

variable [Fintype V] {P : List (Point G A)} {N : Finset (Sym2 (Point G A))}

theorem expand_pairs (h : AlternatingPairs (matching G A) N none P) :
    ∃ L, P = pairPath G A L := by
  induction h with
  | last h _ =>
    obtain ⟨b,_,he⟩ := Finset.mem_image.mp h
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨[(b,false)],rfl⟩
    · exact ⟨[(b,true)],rfl⟩
  | step h _ _ ih =>
    obtain ⟨b,_,he⟩ := Finset.mem_image.mp h
    obtain ⟨L,hL⟩ := ih
    rw [hL]
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨(b,false) :: L,rfl⟩
    · exact ⟨(b,true) :: L,rfl⟩

/-- An alternating path with distinct contacts realizes a simple ear
using one more purchased label than there are visited blocks. -/
theorem realize_path [Fintype E] {e f : E}
    (hM : AlternatingPairs (matching G A) N none P)
    (hN : IsEdgeMatching (graph G A hm o S) N) (hn : P.Nodup) (hne : P ≠ [])
    (he : Link G A hm o S none (P.head hne) e)
    (hf : Link G A hm o S (P.getLast hne) none f) (hef : e ≠ f) :
    ∃ L : List (Inactive G A × Bool), ∃ es : List E,
      P = pairPath G A L ∧ L ≠ [] ∧ (L.map Prod.fst).Nodup ∧
      Realized G A hm o S none L (e :: (es ++ [f])) ∧ (e :: (es ++ [f])).Nodup := by
  have hc := (hM.chain (matching_ok G A hm o S) hN).left_of_append
  obtain ⟨L,rfl⟩ := expand_pairs hM
  cases L with
  | nil => exact False.elim (hne rfl)
  | cons x xs =>
    rw [pairPath_last x] at hf
    have hn' := pairPath_nodup hn
    have he' : Link G A hm o S none (some x) e := he
    obtain ⟨es,hreal,hnd⟩ := realize_ear hn' (pairPath_chain hc) he' hf hef
    exact ⟨_,es,rfl,List.cons_ne_nil _ _,hn',hreal,hnd⟩

end MAP.Endpoint
