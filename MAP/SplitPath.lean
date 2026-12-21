/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.EarDecomposition
import MAP.Induced
import MAP.Expose

/-!
# An alternating path through the split root

The vertices of the split graph are the old vertices, under `some`,
and one extra copy of the root, `none`. Deleting the edge matched
to that copy leaves a near-perfect matching on the old vertices.
The alternating path to the old root uses the two prescribed types
of attachment at its ends.
-/

@[expose] public section
namespace MAP.Matching

open Finset SimpleGraph
open Cslib.Combinatorics.HamiltonianAndGallai

variable {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : V} {M N : Finset (Sym2 V)}
    {H : SimpleGraph (Option V)} [DecidableRel H.Adj]
    {P : Finset (Sym2 (Option V))}

omit [Fintype V] [DecidableEq V] in
/-- The final edge of an alternating list belongs to its second matching. -/
theorem AlternatingPairs.last_mem {L : List V}
    (h : AlternatingPairs M N r L) (hne : L ≠ []) : s(L.getLast hne,r) ∈ N := by
  induction h with
  | last _ he => exact he
  | step _ _ _ ih => exact ih (List.cons_ne_nil _ _)

/-- Restrict a perfect matching of the split graph to the old vertices.
The omitted edge determines the unique missed vertex. -/
theorem restrict_split_matching (hproj : ∀ v w, H.Adj (some v) (some w) → G.Adj v w)
    (hp : IsEdgeMatching H P) (hfull : matchedFinset P = univ) :
    ∃ (x : V) (N : Finset (Sym2 V)), H.Adj none (some x) ∧ IsEdgeMatching G N ∧
      matchedFinset N = univ.erase x ∧
      ∀ v w, s(v,w) ∈ N → H.Adj (some v) (some w) := by
  obtain ⟨z,_,hz⟩ := paired_of_covered hfull none (mem_univ _)
  have hadj : H.Adj none z := H.mem_edgeFinset.mp (hp.1 hz)
  cases z with
  | none => exact False.elim (hadj.ne rfl)
  | some x =>
    let f : V ↪ Option V := Function.Embedding.some
    let N := P.preimage f.sym2Map f.sym2Map.injective.injOn
    have mem (v w : V) : s(v,w) ∈ N ↔ s(some v,some w) ∈ P := mem_preimage
    have hsub : N.map f.sym2Map ⊆ P := by
      intro e he
      obtain ⟨d,hd,rfl⟩ := mem_map.mp he
      exact mem_preimage.mp hd
    have hn : IsEdgeMatching (H.comap some) N :=
      (matching_map_iff (G := H) (H := H.comap some) f (fun _ _ => Iff.rfl)).mp
        (edgeMatching_subset hp hsub)
    have hle : H.comap some ≤ G := fun v w hvw => hproj v w hvw
    refine ⟨x,N,hadj,edge_matching_mono hle hn,?_,
      fun v w h => H.mem_edgeFinset.mp (hp.1 ((mem v w).mp h))⟩
    ext v
    constructor
    · intro hv
      obtain ⟨w,_,hvw⟩ := paired_of_covered rfl v hv
      refine mem_erase.mpr ⟨?_,mem_univ _⟩
      rintro rfl
      rw [Sym2.eq_swap] at hz
      cases edgeMatching_eq_of_mk_mem hp hz ((mem v w).mp hvw)
    · intro hv
      obtain ⟨w,_,hvw⟩ := paired_of_covered hfull (some v) (mem_univ _)
      cases w with
      | none =>
        rw [Sym2.eq_swap] at hvw
        exact False.elim ((mem_erase.mp hv).1
          (Option.some.inj (edgeMatching_eq_of_mk_mem hp hvw hz)))
      | some w =>
        exact mem_filter.mpr ⟨mem_univ _,_,(mem v w).mpr hvw,Sym2.mem_mk_left ..⟩

/-- A perfect matching after splitting the root gives an alternating
path of complete M-pairs. Its first and last contacts attach to the
separate copies of the root in the split graph. -/
theorem split_path (hm : IsEdgeMatching G M) (hcov : matchedFinset M = univ.erase r)
    (hroot : ¬ H.Adj none (some r))
    (hproj : ∀ v w, H.Adj (some v) (some w) → G.Adj v w)
    (hp : IsEdgeMatching H P) (hfull : matchedFinset P = univ) :
    ∃ (x : V) (l : List V) (N : Finset (Sym2 V)), H.Adj none (some x) ∧
      (x :: l).Nodup ∧ r ∉ x :: l ∧ IsEdgeMatching G N ∧
      AlternatingPairs M N r (x :: l) ∧
      H.Adj (some ((x :: l).getLast (List.cons_ne_nil _ _))) (some r) := by
  obtain ⟨x,N,hx,hn,hN,hback⟩ := restrict_split_matching hproj hp hfull
  have hxU : x ∈ univ.erase r := mem_erase.mpr ⟨fun h => hroot (h ▸ hx),mem_univ _⟩
  have hmiss (w : V) (_ : w ∈ univ.erase r) (hxw : s(x,w) ∈ N) : False := by
    have h : x ∈ matchedFinset N :=
      mem_filter.mpr ⟨mem_univ _,_,hxw,Sym2.mem_mk_left ..⟩
    rw [hN] at h
    exact notMem_erase _ _ h
  have hcover (v : V) (_ : v ∈ univ.erase r) (hvx : v ≠ x) :
      ∃ w ∈ univ.erase r ∪ {r}, s(v,w) ∈ N := by
    obtain ⟨w,_,hvw⟩ := paired_of_covered hN v (mem_erase.mpr ⟨hvx,mem_univ _⟩)
    exact ⟨w,by by_cases hw : w = r <;> simp [hw],hvw⟩
  obtain ⟨b,hb,l,hnd,hsub,hpath⟩ :=
    trace_alternating_pairs hm hn (paired_of_covered hcov) hxU hmiss hcover
  obtain rfl := mem_singleton.mp hb
  exact ⟨x,l,N,hx,hnd,fun h => notMem_erase _ _ (hsub (List.mem_toFinset.mpr h)),
    hn,hpath,hback _ _ (hpath.last_mem _)⟩

end MAP.Matching
