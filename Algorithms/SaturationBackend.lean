/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Backend
public import MAP.Saturation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold

/-!
# Encoded separator search

Input consists of component names, incidence pairs (component, vertex),
and the initial separator in the order of the intended deletion trials.
Duplicate entries in all three lists are allowed. The left names are
encoded by even integers and the right names by odd integers.
-/

@[expose] public section
namespace MAP.Backend.Separator

open Finset MAP.Separator MAP.Matching
open Cslib.Combinatorics.HamiltonianAndGallai
open Cslib.Complexity Turing.MultiTapeTM

/-- First list the component names, then the pairs (component, neighbour). -/
abbrev Data := List ℕ × List (ℕ × ℕ)

abbrev encNames := encList encNat
abbrev encData := encProd encNames encEdgeList

/-- External neighbours stored by the given incidence list. -/
def neighbourhood (p : Data) (d : ℕ) : Finset ℕ :=
  ((p.2.filter fun e => decide (e.1 = d)).map Prod.snd).toFinset

/-- Components all of whose neighbours are in S. -/
def leftNames (p : Data) (S : List ℕ) : List ℕ :=
  p.1.filter fun d => p.2.all fun e => decide (e.1 ≠ d) || decide (e.2 ∈ S)

/-- Erase every occurrence of b. -/
def remove (S : List ℕ) (b : ℕ) : List ℕ :=
  S.filter fun a => decide (a ≠ b)

/-- A bipartite graph in the matching solver's input format. The solver
restricts the edge list to the declared names, so we may reuse the entire
list of incidences at every iteration. -/
def encode (L R : List ℕ) (edges : List (ℕ × ℕ)) : Cslib.Complexity.Graph :=
  ⟨(L.map fun d => d + d) ++ (R.map fun a => a + a + 1),
    edges.map fun e => (e.1 + e.1, e.2 + e.2 + 1)⟩

/-- Count distinct names on the left, including isolated components. -/
def count (L : List ℕ) : ℕ :=
  (Cslib.Complexity.Graph.mk L []).distinctVertices.length

/-- Match the confined components into the remaining separator. -/
def test (p : Data) (S : List ℕ) (b : ℕ) : Bool :=
  let L := leftNames p S
  decide (size (encode L (remove S b) p.2) = count L)

/-- A failed matching query certifies the presence of a qualifying set. -/
def passes (p : Data) (S : List ℕ) : Bool :=
  S.any fun b => !test p S b

def step (p : Data) (S : List ℕ) (b : ℕ) : List ℕ :=
  let T := remove S b
  if passes p T then T else S

/-- A deterministic single pass, in the order of the input separator. -/
def solve (input : Data × List ℕ) : List ℕ :=
  input.2.foldl (step input.1) input.2

@[simp] theorem mem_neighbourhood (p : Data) (d a : ℕ) :
    a ∈ neighbourhood p d ↔ (d,a) ∈ p.2 := by
  simp only [neighbourhood,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨x,y⟩,⟨he,hx⟩,hy⟩
    change x = d at hx
    change y = a at hy
    exact hx ▸ hy ▸ he
  · exact fun h => ⟨(d,a),⟨h,rfl⟩,rfl⟩

theorem leftNames_spec (p : Data) (S : List ℕ) :
    (leftNames p S).toFinset = confined p.1.toFinset (neighbourhood p) S.toFinset := by
  ext d
  simp only [leftNames,List.mem_toFinset,List.mem_filter,List.all_eq_true,
    Bool.or_eq_true,decide_eq_true_eq,confined,mem_filter]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro h a ha
    exact List.mem_toFinset.mpr ((h (d,a) ((mem_neighbourhood _ _ _).mp ha)).resolve_left
      (fun h => h rfl))
  · rintro h ⟨d',a⟩ he
    by_cases hn : d' = d
    · subst d'
      exact .inr (List.mem_toFinset.mp (h ((mem_neighbourhood _ _ _).mpr he)))
    · exact .inl hn

theorem remove_spec (S : List ℕ) (b : ℕ) :
    (remove S b).toFinset = S.toFinset.erase b := by
  ext a
  simp [remove,and_comm]

theorem count_spec (L : List ℕ) : count L = L.toFinset.card :=
  Cslib.Complexity.Graph.length_distinctVertices _


/-- Correctness of one native matching query after renumbering. -/
theorem size_of_labels {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (G : Cslib.Complexity.Graph)
    (label : V → ℕ) (hinj : Function.Injective label)
    (hvertices : ∀ i, i ∈ G.vertices ↔ ∃ v, label v = i)
    (hadj : ∀ u v, H.Adj u v ↔ G.toSimpleGraph.Adj (label u) (label v)) :
    size G = maxMatchingSize H := by
  let f : V ↪ {v // v ∈ G.vertices} :=
    ⟨fun v => ⟨label v, (hvertices _).mpr ⟨v,rfl⟩⟩, fun _ _ h => hinj (congrArg Subtype.val h)⟩
  have hf : ∀ u v, H.Adj u v ↔ G.induced.Adj (f u) (f v) := hadj
  have full : univ.map f = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨v,hv⟩ := (hvertices x.val).mp x.property
    exact mem_map.mpr ⟨v,mem_univ _,Subtype.ext hv⟩
  obtain ⟨M,hm⟩ := exists_isMaxEdgeMatching H
  have hm' := (maxOn_map_iff (G := G.induced) (H := H) f hf).mpr hm
  rw [full] at hm'
  rw [solver_size]
  refine le_antisymm ?_ ?_
  · obtain ⟨N,hn,hN⟩ := exists_isMaxEdgeMatching G.induced
    simpa only [hN,card_map,hm.2] using hm'.2.2 N hn (subset_univ _)
  · simpa only [card_map,hm.2] using matching_card_le_max G.induced hm'.1

/-- Left and right names are allowed to overlap before tagging. -/
def tag {L R : Finset ℕ} : ↥L ⊕ ↥R → ℕ
  | .inl d => d.val + d.val
  | .inr a => a.val + a.val + 1

theorem tag_injective {L R : Finset ℕ} : Function.Injective (tag (L := L) (R := R)) := by
  rintro (d|a) (d'|a') h <;> simp only [tag] at h
  · exact congrArg Sum.inl (Subtype.ext (by omega))
  · omega
  · omega
  · exact congrArg Sum.inr (Subtype.ext (by omega))

theorem encode_vertices (L R : List ℕ) (edges : List (ℕ × ℕ))
    {U W : Finset ℕ} (hU : L.toFinset = U) (hW : R.toFinset = W) (i : ℕ) :
    i ∈ (encode L R edges).vertices ↔ ∃ v : ↥U ⊕ ↥W, tag v = i := by
  subst U W
  simp only [encode,List.mem_append,List.mem_map]
  constructor
  · rintro (⟨d,hd,h⟩ | ⟨a,ha,h⟩)
    · exact ⟨.inl ⟨d,List.mem_toFinset.mpr hd⟩,h⟩
    · exact ⟨.inr ⟨a,List.mem_toFinset.mpr ha⟩,h⟩
  · rintro ⟨d | a,h⟩
    · exact .inl ⟨d.val,List.mem_toFinset.mp d.property,h⟩
    · exact .inr ⟨a.val,List.mem_toFinset.mp a.property,h⟩

private theorem encode_edge_iff (L R : List ℕ) (edges : List (ℕ × ℕ)) (x y : ℕ) :
    (x,y) ∈ (encode L R edges).edges ↔
      ∃ d a, (d,a) ∈ edges ∧ d+d = x ∧ a+a+1 = y := by
  simp only [encode,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨d,a⟩,h,he⟩
    exact ⟨d,a,h,he⟩
  · rintro ⟨d,a,h,he⟩
    exact ⟨(d,a),h,he⟩

private theorem encode_cross (L R : List ℕ) (edges : List (ℕ × ℕ)) (d a : ℕ) :
    (d,a) ∈ edges ↔ (encode L R edges).toSimpleGraph.Adj (d+d) (a+a+1) := by
  rw [Cslib.Complexity.Graph.toSimpleGraph_adj,encode_edge_iff,encode_edge_iff]
  constructor
  · intro h
    exact ⟨by omega,.inl ⟨d,a,h,rfl,rfl⟩⟩
  · rintro ⟨_,⟨e,b,h,he,hb⟩ | ⟨e,b,h,he,hb⟩⟩
    · have h₁ : e = d := by omega
      have h₂ : b = a := by omega
      exact h₁ ▸ h₂ ▸ h
    · omega

theorem encode_adj (p : Data) (L R : List ℕ) {U W : Finset ℕ} (u v : ↥U ⊕ ↥W) :
    (incidenceGraph (fun (d : ↥U) (a : ↥W) => a.val ∈ neighbourhood p d.val)).Adj u v ↔
      (encode L R p.2).toSimpleGraph.Adj (tag u) (tag v) := by
  cases u <;> cases v
  · simp only [incidenceGraph,tag,Cslib.Complexity.Graph.toSimpleGraph_adj,encode_edge_iff]
    exact ⟨False.elim, fun ⟨_,h⟩ => by rcases h with ⟨d,a,_,_,_⟩|⟨d,a,_,_,_⟩ <;> omega⟩
  · exact (mem_neighbourhood p _ _).trans (encode_cross L R p.2 _ _)
  · exact (mem_neighbourhood p _ _).trans ((encode_cross L R p.2 _ _).trans
      ⟨fun h => h.symm,fun h => h.symm⟩)
  · simp only [incidenceGraph,tag,Cslib.Complexity.Graph.toSimpleGraph_adj,encode_edge_iff]
    exact ⟨False.elim, fun ⟨_,h⟩ => by rcases h with ⟨d,a,_,_,_⟩|⟨d,a,_,_,_⟩ <;> omega⟩

theorem size_spec (p : Data) (S : List ℕ) (b : ℕ) :
    size (encode (leftNames p S) (remove S b) p.2) =
      maxMatchingSize (saturationGraph p.1.toFinset (neighbourhood p) S.toFinset b) :=
  size_of_labels _ _ tag tag_injective
    (encode_vertices _ _ _ (leftNames_spec p S) (remove_spec S b)) (encode_adj p _ _)

theorem test_spec (p : Data) (S : List ℕ) (b : ℕ) :
    test p S b = true ↔ Saturates p.1.toFinset (neighbourhood p) S.toFinset b := by
  simp only [test,decide_eq_true_eq,size_spec,count_spec,leftNames_spec,saturates_iff_size]


theorem passes_spec (p : Data) (S : List ℕ)
    (hne : ∀ d ∈ p.1.toFinset, (neighbourhood p d).Nonempty) :
    passes p S = true ↔ Contains p.1.toFinset (neighbourhood p) S.toFinset := by
  rw [contains_iff_failure hne]
  simp only [passes,List.any_eq_true,Bool.not_eq_true',Bool.eq_false_iff,
    ne_eq,test_spec,List.mem_toFinset]

/-- Refinement of the one-pass finset pruning procedure. The abstract
predicate is used only to compare the results of the two folds. -/
theorem solve_fold (p : Data) (order S : List ℕ)
    (hne : ∀ d ∈ p.1.toFinset, (neighbourhood p d).Nonempty)
    {ok : Finset ℕ → Bool}
    (hok : ∀ B, ok B = true ↔ Contains p.1.toFinset (neighbourhood p) B) :
    (order.foldl (step p) S).toFinset = prune ok order S.toFinset := by
  induction order generalizing S with
  | nil => rfl
  | cons b rest ih =>
    rw [List.foldl_cons,ih,prune]
    have h : passes p (remove S b) = true ↔ ok (S.toFinset.erase b) = true := by
      rw [passes_spec _ _ hne,remove_spec,hok]
    simp only [step,h]
    split
    · rw [remove_spec]
    · rfl

/-- The greedy program finds a minimal nonempty qualifying subset given
the separator size and neighbourhood assumptions of Section 3. -/
theorem solve_spec (p : Data) (B : List ℕ)
    (hB : B.toFinset.Nonempty) (hcard : B.toFinset.card ≤ p.1.toFinset.card)
    (hsub : ∀ d ∈ p.1.toFinset, neighbourhood p d ⊆ B.toFinset)
    (hne : ∀ d ∈ p.1.toFinset, (neighbourhood p d).Nonempty) :
    let F := (solve (p,B)).toFinset
    F ⊆ B.toFinset ∧ Minimal p.1.toFinset (neighbourhood p) F := by
  classical
  let ok (S : Finset ℕ) := decide (Contains p.1.toFinset (neighbourhood p) S)
  have hok (S : Finset ℕ) : ok S = true ↔ Contains p.1.toFinset (neighbourhood p) S :=
    decide_eq_true_iff
  simp only [solve,solve_fold p B B hne hok]
  exact prune_minimal (fun S _ => hok S) (contains_of_card hB hcard hsub)
    (fun _ hb => List.mem_toFinset.mp hb)

/-- Intermediate states are sublists even if the input violates the
mathematical assumptions of the separator theorem. -/
theorem fold_sublist (p : Data) (order S : List ℕ) :
    (order.foldl (step p) S).Sublist S := by
  induction order generalizing S with
  | nil => exact List.Sublist.refl _
  | cons b rest ih =>
    rw [List.foldl_cons]
    refine (ih _).trans ?_
    simp only [step]
    split
    · exact List.filter_sublist
    · exact List.Sublist.refl _


section Time

attribute [local fun_prop] MAP.Backend.size_polytime

theorem remove_polytime :
    ComputableInPolyTime (fun x : List ℕ × ℕ => remove x.1 x.2)
      (encProd encNames encNat) encNames := by
  unfold remove
  fun_prop

theorem leftNames_polytime :
    ComputableInPolyTime (fun x : Data × List ℕ => leftNames x.1 x.2)
      (encProd encData encNames) encNames := by
  unfold leftNames
  fun_prop

theorem encode_polytime :
    ComputableInPolyTime (fun x : (List ℕ × List ℕ) × List (ℕ × ℕ) =>
      encode x.1.1 x.1.2 x.2) (encProd (encProd encNames encNames) encEdgeList) encGraph := by
  unfold encode
  fun_prop

theorem count_polytime :
    ComputableInPolyTime count encNames encUnary := by
  unfold count
  fun_prop

attribute [local fun_prop] count_polytime remove_polytime encode_polytime leftNames_polytime

theorem test_polytime :
    ComputableInPolyTime (fun x : (Data × List ℕ) × ℕ => test x.1.1 x.1.2 x.2)
      (encProd (encProd encData encNames) encNat) encBool := by
  have hp := ComputableInPolyTime.fst (encProd encData encNames) encNat
  have hb := ComputableInPolyTime.snd (encProd encData encNames) encNat
  have hl := leftNames_polytime.comp hp
  have hr := remove_polytime.comp (hp.snd'.prod hb)
  have he := hp.fst'.snd'
  have hg := encode_polytime.comp ((hl.prod hr).prod he)
  exact ComputableInPolyTime.decide_eq' (size_polytime.comp hg) (count_polytime.comp hl)

attribute [local fun_prop] test_polytime

theorem passes_polytime :
    ComputableInPolyTime (fun x : Data × List ℕ => passes x.1 x.2)
      (encProd encData encNames) encBool := by
  unfold passes
  fun_prop

attribute [local fun_prop] passes_polytime

theorem step_polytime :
    ComputableInPolyTime (fun x : (Data × List ℕ) × ℕ => step x.1.1 x.1.2 x.2)
      (encProd (encProd encData encNames) encNat) encNames := by
  unfold step
  fun_prop

theorem solve_polytime :
    ComputableInPolyTime solve (encProd encData encNames) encNames := by
  have hp : ComputableInPolyTime (fun x : Data × List ℕ => x.1)
      (encProd encData encNames) encData := by fun_prop
  have hs : ComputableInPolyTime (fun x : Data × List ℕ => x.2)
      (encProd encData encNames) encNames := by fun_prop
  exact ComputableInPolyTime.foldlWith (encA := encNat) (step := step)
    hp hs hs step_polytime hs.polyBounded_length
    (fun x i _ => length_encList_sublist encNat (fold_sublist x.1 (x.2.take i) x.2))

end Time

end MAP.Backend.Separator
