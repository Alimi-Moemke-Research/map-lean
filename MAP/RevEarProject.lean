/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.RevEarBasic
public import MAP.EarDecomposition
public import MAP.Recursion

/-!
# Projecting odd ears to an ordinary ear decomposition

Projection may identify consecutive vertices or make a walk visit an
old or a new vertex more than once. Split at old vertices. For a repeated
new vertex, first omit the closed subwalk between its two occurrences,
then process that subwalk with the vertex already present.

The quantity charged for an internal list of length k is k rounded up to
an even number. Either split removes one entry and partitions the rest
into two lists. The sum of the two rounded lengths is at most the old
rounded length. Hence projecting a whole odd ear decomposition costs
at most the number of vertices before projection.
-/

@[expose] public section
namespace MAP.RevEar

open Finset MAP.Matching Cslib.Combinatorics.HamiltonianAndGallai

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {r a b : V}
    {S : Finset V} {n : ℕ} {L : List V}

omit [DecidableEq V] in
private theorem repeat_split (hn : ¬ L.Nodup) :
    ∃ (p : List V) (x : V) (q t : List V), L = p ++ x :: (q ++ x :: t) := by
  induction L with
  | nil => exact False.elim (hn .nil)
  | cons y l ih =>
    by_cases h : y ∈ l
    · obtain ⟨q,t,rfl⟩ := List.append_of_mem h
      exact ⟨[],y,q,t,rfl⟩
    obtain ⟨p,x,q,t,rfl⟩ := ih (fun h' => hn (List.nodup_cons.mpr ⟨h,h'⟩))
    exact ⟨y :: p,x,q,t,rfl⟩

omit [DecidableEq V] in
private theorem strong_chain (hp : L.IsChain (fun x y => x = y ∨ G.Adj x y))
    (hn : L.Nodup) : L.IsChain G.Adj := by
  have hd : L.IsChain (· ≠ ·) := List.Pairwise.isChain hn
  rw [List.isChain_iff_forall_rel_of_append_cons_cons] at hp hd ⊢
  intro x y p t e
  exact (hp e).resolve_left (hd e)

private theorem ordinary_chain
    (ha : a ∈ S) (hb : b ∈ S)
    (hp : (a :: (L ++ [b])).IsChain (fun x y => x = y ∨ G.Adj x y))
    (hf : Disjoint S L.toFinset) (hn : L.Nodup) (hne : L ≠ []) :
    (a :: (L ++ [b])).IsChain G.Adj := by
  have hx : a ∉ L := fun h => disjoint_left.mp hf ha (List.mem_toFinset.mpr h)
  have hy : b ∉ L := fun h => disjoint_left.mp hf hb (List.mem_toFinset.mpr h)
  have hn' : (L ++ [b]).Nodup := by
    refine List.nodup_append.mpr ⟨hn,List.nodup_singleton _,?_⟩
    intro x h y hy' e
    exact hy ((e.trans (List.mem_singleton.mp hy')) ▸ h)
  have hp' : ((a :: L) ++ [b]).IsChain (fun x y => x = y ∨ G.Adj x y) := hp
  have left := strong_chain hp'.left_of_append (List.nodup_cons.mpr ⟨hx,hn⟩)
  have right := strong_chain (List.isChain_cons.mp hp).2 hn'
  exact List.IsChain.append_overlap (l₁ := [a]) left right hne

private theorem round_split (i j k : ℕ) (h : i + j + 1 = k) :
    i + i % 2 + (j + j % 2) ≤ k + k % 2 := by omega

/-- Adding a projected walk increases the number of covered vertices
plus the number of even ears by at most its rounded internal length. -/
theorem Decomp.add_walk (old : Decomp G r S n) (ha : a ∈ S) (hb : b ∈ S)
    (hp : (a :: (L ++ [b])).IsChain (fun x y => x = y ∨ G.Adj x y)) :
    ∃ m, Decomp G r (S ∪ L.toFinset) m ∧
      (S ∪ L.toFinset).card + m ≤ S.card + n + (L.length + L.length % 2) := by
  induction L using (measure List.length).wf.induction generalizing S a b n with
  | h L ih =>
    by_cases he : L = []
    · subst L
      exact ⟨n,by simpa using old,by simp⟩
    by_cases hf : Disjoint S L.toFinset
    · by_cases hn : L.Nodup
      · refine ⟨_,old.add ha hb (ordinary_chain ha hb hp hf hn he) hf hn,?_⟩
        rw [card_union_of_disjoint hf, List.toFinset_card_of_nodup hn]
        omega
      -- Close a repeated subwalk only after its base has been introduced.
      obtain ⟨p,x,q,t,rfl⟩ := repeat_split hn
      simp only [List.append_assoc,List.cons_append] at hp
      obtain ⟨left,rest⟩ := List.isChain_cons_split.mp hp
      obtain ⟨mid,right⟩ := List.isChain_cons_split.mp rest
      have outer : (a :: ((p ++ x :: t) ++ [b])).IsChain (fun u v => u = v ∨ G.Adj u v) := by
        simp only [List.append_assoc,List.cons_append]
        exact List.isChain_cons_split.mpr ⟨left,right⟩
      obtain ⟨m,hm,hcost⟩ := ih (p ++ x :: t) (by
        change (p ++ x :: t).length < (p ++ x :: (q ++ x :: t)).length
        simp only [List.length_append,List.length_cons]
        omega) old ha hb outer
      have hx : x ∈ S ∪ (p ++ x :: t).toFinset := by simp
      obtain ⟨k,hk,hcost'⟩ := ih q (by
        change q.length < (p ++ x :: (q ++ x :: t)).length
        simp only [List.length_append,List.length_cons]
        omega) hm hx hx mid
      have hset : S ∪ (p ++ x :: t).toFinset ∪ q.toFinset =
          S ∪ (p ++ x :: (q ++ x :: t)).toFinset := by
        ext z
        simp only [mem_union,List.mem_toFinset,List.mem_append,List.mem_cons]
        tauto
      rw [← hset]
      have hbound := round_split (p ++ x :: t).length q.length
        (p ++ x :: (q ++ x :: t)).length (by simp only [List.length_append,List.length_cons]; omega)
      exact ⟨k,hk,by omega⟩
    -- An old vertex is an available attachment for both parts.
    obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp hf
    obtain ⟨p,q,rfl⟩ := List.append_of_mem (List.mem_toFinset.mp hx')
    simp only [List.append_assoc,List.cons_append] at hp
    obtain ⟨left,right⟩ := List.isChain_cons_split.mp hp
    obtain ⟨m,hm,hcost⟩ := ih p (by
        change p.length < (p ++ x :: q).length
        simp only [List.length_append,List.length_cons]
        omega) old ha hx left
    obtain ⟨k,hk,hcost'⟩ := ih q (by
        change q.length < (p ++ x :: q).length
        simp only [List.length_append,List.length_cons]
        omega) hm (mem_union_left _ hx) (mem_union_left _ hb) right
    have hset : S ∪ (p ++ x :: q).toFinset = S ∪ p.toFinset ∪ q.toFinset := by
      rw [List.toFinset_append,List.toFinset_cons,union_insert,union_insert,
        insert_eq_of_mem (mem_union_left _ hx),union_assoc]
    rw [hset]
    have hbound := round_split p.length q.length (p ++ x :: q).length
      (by simp only [List.length_append,List.length_cons]; omega)
    exact ⟨k,hk,by omega⟩

variable {U : Type*} [Fintype U] [DecidableEq U] {K : SimpleGraph U}
    [DecidableRel K.Adj] {M : Finset (Sym2 U)} {T : Finset U} {u : U}

/-- Every prefix of the projected decomposition has at most as many
even ears as there are redundant representatives in the prefix. -/
theorem project_steps (π : U → V) (adj : ∀ x y, K.Adj x y → π x = π y ∨ G.Adj (π x) (π y))
    (hm : IsEdgeMatching K M) (path : Relation.ReflTransGen (EarStep K M) {u} T) :
    ∃ n, Decomp G (π u) (T.image π) n ∧ (T.image π).card + n ≤ T.card := by
  induction path with
  | refl =>
    refine ⟨0,?_,by simp⟩
    rw [image_singleton]
    exact .start
  | @tail S T _ step ih =>
    obtain ⟨n,old,hold⟩ := ih
    obtain ⟨a,ha,b,hb,L,hp,hf,hn,he,_,_,rfl⟩ := step.chain hm
    have chain : (π a :: (L.map π ++ [π b])).IsChain (fun x y => x = y ∨ G.Adj x y) := by
      have h : ((a :: (L ++ [b])).map π).IsChain (fun x y => x = y ∨ G.Adj x y) :=
        (List.isChain_map _).mpr (hp.imp (fun x y e => adj x y e))
      simpa only [List.map_cons,List.map_append,List.map_nil] using h
    obtain ⟨m,hm',hcost⟩ := old.add_walk (mem_image_of_mem π ha) (mem_image_of_mem π hb) chain
    rw [image_union,← List.toFinset_map]
    refine ⟨m,hm',?_⟩
    rw [List.length_map,Nat.even_iff.mp he] at hcost
    rw [card_union_of_disjoint hf, List.toFinset_card_of_nodup hn]
    omega

/-- A factor-critical graph mapping onto G by contracting or preserving
each adjacency gives a rooted ear decomposition of its image. The even-ear
count does not exceed the number of vertices lost under the map. -/
theorem of_projection (π : U → V) (adj : ∀ x y, K.Adj x y → π x = π y ∨ G.Adj (π x) (π y))
    (hc : IsFactorCritical K) (u : U) :
    ∃ n, Decomp G (π u) (univ.image π) n ∧
      (univ.image π).card + n ≤ Fintype.card U := by
  obtain ⟨M,hm,path⟩ := (factorCritical_iff_ear_decomposition u).mp hc
  simpa only [card_univ] using project_steps π adj hm path

/-- Starting the odd ear decomposition at a representative of any given
root gives the same bound on the number of even ears for that root. -/
theorem of_expandable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n : ℕ} (h : MAP.Twins.Expandable G univ n) (r : V) :
    ∃ k ≤ n, Decomp G r univ k := by
  obtain ⟨U,fin,dec,K,rel,π,hc,hπ,hadj,hsize⟩ := h
  obtain ⟨u,_,hu⟩ := mem_image.mp (show r ∈ univ.image π by rw [hπ]; exact mem_univ _)
  obtain ⟨k,hk,hcost⟩ := of_projection π (fun x y e => ((hadj x y).mp e).2) hc u
  rw [hπ] at hk hcost
  rw [hu] at hk
  exact ⟨k,by omega,hk⟩

end MAP.RevEar
