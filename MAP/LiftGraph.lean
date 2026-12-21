/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.LiftSpace
public import MAP.Mass
public import MAP.Induced

/-!
# Adjacencies of the graph used to lift the quotient expansion

Inside X we keep the given representatives. Each outside vertex stays
at its original projection. A new copy for an odd run takes the projection
of its attachment in X.
-/

@[expose] public section
namespace MAP.Lift

open Finset MAP.Matching Cslib.Multigraph
open Cslib.Combinatorics.HamiltonianAndGallai

variable {V U W : Type} [DecidableEq V] {X : Finset V}
    (G : SimpleGraph V) (π : U → V) (q : W → Mass.Quotient X) (x : V)

/-- The value x is a default only for unused outer names above the
contracted vertex. Padding names inherit their inner attachment. -/
def project : Index U W → V
  | .inl u => π u
  | .inr (.inl w) => ((q w).map Subtype.val).getD x
  | .inr (.inr (u,_)) => π u

omit [DecidableEq V] in
@[simp] theorem project_inner (u : U) : project π q x (inner u) = π u := rfl
omit [DecidableEq V] in
@[simp] theorem project_pad (u : U) (w : W) : project π q x (pad u w) = π u := rfl

omit [DecidableEq V] in
theorem project_outer {w : W} {v : {a : V // a ∉ X}} (hw : q w = some v) :
    project π q x (outer w) = v.val := by
  simp [outer, project, hw]

/-- Every distinct pair of names with equal or adjacent projections
is adjacent in the lift. The final expansion uses an induced subgraph. -/
def graph : SimpleGraph (Index U W) where
  Adj a b := a ≠ b ∧ (project π q x a = project π q x b ∨
    G.Adj (project π q x a) (project π q x b))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp Eq.symm SimpleGraph.Adj.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance graphDecidable [DecidableEq U] [DecidableEq W] [DecidableRel G.Adj] :
    DecidableRel (graph G π q x).Adj := by
  intro a b
  unfold graph
  dsimp only
  infer_instance

omit [DecidableEq V] in
theorem graph_adj {a b : Index U W} :
    (graph G π q x).Adj a b ↔ a ≠ b ∧ (project π q x a = project π q x b ∨
      G.Adj (project π q x a) (project π q x b)) := Iff.rfl

/-- A quotient adjacency is witnessed by an original edge with
endpoints projecting in the required order. -/
theorem quotient_witness {r s : Mass.Quotient X} (h : (Mass.contractGraph G X).Adj r s) :
    ∃ a b, Mass.collapse X a = r ∧ Mass.collapse X b = s ∧ G.Adj a b := by
  obtain ⟨_,⟨⟨e,he⟩,_⟩,hc⟩ := toSimpleGraph_adj.mp h
  obtain ⟨a,b⟩ := e
  change s(Mass.collapse X a, Mass.collapse X b) = s(r,s) at hc
  have ha := G.mem_edgeSet.mp he
  rcases Sym2.eq_iff.mp hc with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact ⟨a,b,h1,h2,ha⟩
  · exact ⟨b,a,h2,h1,ha.symm⟩

theorem collapse_eq_none {v : V} : Mass.collapse X v = none ↔ v ∈ X := by
  by_cases hv : v ∈ X <;> simp [Mass.collapse,hv]

theorem collapse_eq_some {v : V} {u : {a : V // a ∉ X}} :
    Mass.collapse X v = some u ↔ v = u.val := by
  constructor
  · intro h
    unfold Mass.collapse at h
    split at h
    · contradiction
    · exact congrArg Subtype.val (Option.some.inj h)
  · rintro rfl
    simp [Mass.collapse, u.property]

theorem outside_adj {r s : {v : V // v ∉ X}}
    (h : (Mass.contractGraph G X).Adj (some r) (some s)) : G.Adj r.val s.val := by
  obtain ⟨a,b,ha,hb,hab⟩ := quotient_witness G h
  rwa [collapse_eq_some.mp ha, collapse_eq_some.mp hb] at hab

theorem attach_adj {s : {v : V // v ∉ X}}
    (h : (Mass.contractGraph G X).Adj none (some s)) : ∃ v ∈ X, G.Adj v s.val := by
  obtain ⟨a,b,ha,hb,hab⟩ := quotient_witness G h
  exact ⟨a,collapse_eq_none.mp ha,by rwa [collapse_eq_some.mp hb] at hab⟩

/-- Any choice of an outside copy can be attached to a representative
of a suitable original endpoint of the witnessing edge. -/
theorem graph_space [Fintype U] {K : SimpleGraph W} (hπ : univ.image π = X)
    (hq : ∀ a b, K.Adj a b ↔ a ≠ b ∧
      (q a = q b ∨ (Mass.contractGraph G X).Adj (q a) (q b))) :
    Space K (fun w => q w = none) (graph G π q x) := by
  constructor
  · intro a b ha hb hadj
    obtain ⟨r,hr⟩ := Option.ne_none_iff_exists'.mp ha
    obtain ⟨s,hs⟩ := Option.ne_none_iff_exists'.mp hb
    rw [graph_adj, project_outer π q x hr, project_outer π q x hs]
    refine ⟨fun h => hadj.ne (Sum.inl.inj (Sum.inr.inj h)), ?_⟩
    have he := ((hq a b).mp hadj).2
    rw [hr,hs] at he
    exact he.imp (fun h => congrArg Subtype.val (Option.some.inj h)) (outside_adj G)
  · intro a b ha hb hadj
    obtain ⟨s,hs⟩ := Option.ne_none_iff_exists'.mp hb
    have he := ((hq a b).mp hadj).2
    change q a = none at ha
    rw [ha,hs] at he
    obtain ⟨v,hv,hvs⟩ := attach_adj G (he.resolve_left (by simp))
    obtain ⟨u,_,hu⟩ := mem_image.mp (hπ.symm ▸ hv : v ∈ univ.image π)
    refine ⟨u,?_⟩
    rw [graph_adj, project_inner, project_outer π q x hs, hu]
    exact ⟨Sum.inl_ne_inr,.inr hvs⟩
  · exact fun _ _ => ⟨Sum.inl_ne_inr,.inl rfl⟩
  · exact fun _ _ _ h => ⟨fun he => Sum.inr_ne_inl (Sum.inr.inj he),h.2⟩

/-- The subgraph initially built in the lift is isomorphic to the
given factor-critical expansion of the inner graph. -/
theorem inner_critical [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    [DecidableRel G.Adj] {J : SimpleGraph U} [DecidableRel J.Adj]
    (hj : IsFactorCritical J)
    (hπ : ∀ a b, J.Adj a b ↔ a ≠ b ∧ (π a = π b ∨ G.Adj (π a) (π b))) :
    IsFactorCritical ((graph G π q x).induce
      (↑(univ.image inner : Finset (Index U W)) : Set (Index U W))) := by
  let f : U ↪ Index U W := ⟨inner,fun _ _ h => Sum.inl.inj h⟩
  have ha (a b : U) : J.Adj a b ↔ (graph G π q x).Adj (f a) (f b) := by
    rw [hπ, graph_adj, f.injective.ne_iff]
    rfl
  have hm : (univ.image inner : Finset (Index U W)) = univ.map f := by
    rw [map_eq_image]
    rfl
  obtain ⟨⟨u⟩,hc⟩ := (factorCritical_iff J).mp hj
  rw [hm]
  refine (factorCritical_induce_iff _ _).mpr ⟨⟨f u,mem_map.mpr ⟨u,mem_univ _,rfl⟩⟩,?_⟩
  intro v hv
  obtain ⟨a,_,rfl⟩ := mem_map.mp hv
  rw [← map_erase]
  exact (exists_matching_map_iff f ha _).mp (hc a)

end MAP.Lift
