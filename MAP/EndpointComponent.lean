/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Endpoint
public import MAP.Contraction

/-!
# Components after deletion of the active root

Each inactive block gives a connected pair of endpoints. Each edge of
the inactive block graph has an original paid label, which joins the
corresponding pairs even before any changes of attachment. Conversely
a change of attachment preserves the two tags of a paid link.
-/

@[expose] public section
namespace MAP.Endpoint

open Finset SimpleGraph Cslib.Multigraph

variable {V F E : Type} (G : Network V F E) (A D : Finset G.Block)
    [DecidableEq V] [DecidableEq F] [Fintype F] [Fintype V]

/-- Endpoints of the blocks in D. The root has no block tag. -/
def component : Finset (Point G A) :=
  univ.filter (fun p => ∃ b ∈ D, tag G A p = some b)

theorem mem_component {p : Point G A} :
    p ∈ component G A D ↔ ∃ b ∈ D, tag G A p = some b :=
  mem_filter.trans (and_iff_right (mem_univ _))

@[simp] theorem some_mem_component {b : Inactive G A} {t : Bool} :
    some (b,t) ∈ component G A D ↔ b.val ∈ D := by
  simp [mem_component,tag]

@[simp] theorem root_notMem_component : none ∉ component G A D := by
  simp [mem_component,tag]

theorem component_nonempty (hsub : D ⊆ univ \ A) (hD : D.Nonempty) :
    (component G A D).Nonempty := by
  obtain ⟨b,hb⟩ := hD
  exact ⟨some (⟨b,(mem_sdiff.mp (hsub hb)).2⟩,false), (some_mem_component G A D).mpr hb⟩

variable (hm : G.FreeMatching) (o : Orientation G) (S : Finset F)

theorem project_mem_component (hsub : D ⊆ univ \ A) {v : V} :
    project G A hm o v ∈ component G A D ↔ G.blockOf hm v ∈ D := by
  rw [mem_component]
  simp only [tag_project]
  by_cases hv : G.blockOf hm v ∈ A
  · have hn : G.blockOf hm v ∉ D := fun h => (mem_sdiff.mp (hsub h)).2 hv
    simp [hv,hn]
  simp [hv]

omit [Fintype V] in
private theorem block_of_admits {x : V} {p : Point G A} {b : G.Block}
    (hx : Admits G A hm o S x p) (hp : tag G A p = some b) :
    G.blockOf hm x = b := by
  rw [hx.1,tag_project] at hp
  split at hp
  · contradiction
  exact Option.some.inj hp

omit [Fintype V] in
/-- Distinct inactive blocks are adjacent exactly when some two of
their endpoints are adjacent. -/
theorem adj_iff_endpoint_adj {b c : G.Block} (hb : b ∉ A) (hc : c ∉ A) (hne : b ≠ c) :
    (G.blockGraph hm).Adj b c ↔
      ∃ p q, tag G A p = some b ∧ tag G A q = some c ∧ (graph G A hm o S).Adj p q := by
  constructor
  · intro h
    obtain ⟨_,e,he⟩ := toSimpleGraph_adj.mp h
    obtain ⟨x,y,hxy⟩ : ∃ x y, G.paid e.val = s(x,y) := by
      obtain ⟨x,y⟩ := G.paid e.val
      exact ⟨x,y,rfl⟩
    change (G.paid e.val).map (G.blockOf hm) = s(b,c) at he
    rw [hxy,Sym2.map_mk,Sym2.eq_iff] at he
    obtain ⟨u,v,hu,hv,he'⟩ : ∃ u v, G.blockOf hm u = b ∧ G.blockOf hm v = c ∧
        G.paid e.val = s(u,v) := by
      rcases he with ⟨hx,hy⟩ | ⟨hx,hy⟩
      · exact ⟨x,y,hx,hy,hxy⟩
      · exact ⟨y,x,hy,hx,hxy.trans Sym2.eq_swap⟩
    have hu' : tag G A (project G A hm o u) = some b := by
      rw [tag_project,hu,ite_eq_right hb]
    have hv' : tag G A (project G A hm o v) = some c := by
      rw [tag_project,hv,ite_eq_right hc]
    refine ⟨_,_,hu',hv',project_paid G A hm o S (toSimpleGraph_adj.mpr ⟨?_,e.val,?_⟩)⟩
    · exact fun he => hne (Option.some.inj
        (hu'.symm.trans ((congrArg (tag G A) he).trans hv')))
    · rw [Function.comp_apply,he',Sym2.map_mk]
  · rintro ⟨p,q,hp,hq,h⟩
    rcases h.2 with he | ⟨e,_,x,y,he,hx,hy⟩
    · exact False.elim (hne (Option.some.inj (hp.symm.trans (he.trans hq))))
    have he' : (G.paid e).map (G.blockOf hm) = s(b,c) := by
      rw [he,Sym2.map_mk,block_of_admits G A hm o S hx hp,block_of_admits G A hm o S hy hq]
    have hlive : ¬ ((G.paid e).map (G.blockOf hm)).IsDiag := by
      rwa [he',Sym2.mk_isDiag_iff]
    exact toSimpleGraph_adj.mpr ⟨hne,⟨e,hlive⟩,he'⟩


/-- Every walk through inactive blocks can be followed inside their
endpoint pairs. A change of side within a pair uses its matching edge. -/
theorem component_connected (hsub : D ⊆ univ \ A)
    (conn : ((G.blockGraph hm).induce (D : Set G.Block)).Connected) :
    ((graph G A hm o S).induce (component G A D : Set (Point G A))).Connected := by
  let C := (component G A D : Set (Point G A))
  let J := (graph G A hm o S).induce C
  have withinPair {p q : C} (he : tag G A p.val = tag G A q.val) : J.Reachable p q := by
    obtain rfl | hne := eq_or_ne p q
    · exact .rfl
    have h : J.Adj p q := ⟨fun h => hne (Subtype.ext h),.inl he⟩
    exact h.reachable
  have inactive (b : (D : Set G.Block)) : b.val ∉ A :=
    (mem_sdiff.mp (hsub b.property)).2
  have walk {b c : (D : Set G.Block)}
      (w : ((G.blockGraph hm).induce (D : Set G.Block)).Walk b c) :
      ∀ p q : C, tag G A p.val = some b.val → tag G A q.val = some c.val → J.Reachable p q := by
    induction w with
    | nil => exact fun _ _ hp hq => withinPair (hp.trans hq.symm)
    | @cons b d c h _ ih =>
      intro p q hp hq
      have hadj : (G.blockGraph hm).Adj b.val d.val := h
      obtain ⟨u,v,hu,hv,huv⟩ := (adj_iff_endpoint_adj G A hm o S (inactive b) (inactive d)
        hadj.ne).mp hadj
      let u' : C := ⟨u,(mem_component G A D).mpr ⟨_,b.property,hu⟩⟩
      let v' : C := ⟨v,(mem_component G A D).mpr ⟨_,d.property,hv⟩⟩
      have hpu : J.Reachable p u' := withinPair (hp.trans hu.symm)
      have hstep : J.Adj u' v' := huv
      exact hpu.trans (hstep.reachable.trans (ih v' q hv hq))
  refine { preconnected := ?_, nonempty := ?_ }
  · intro p q
    obtain ⟨b,hb,hp⟩ := (mem_component G A D).mp p.property
    obtain ⟨c,hc,hq⟩ := (mem_component G A D).mp q.property
    obtain ⟨w⟩ := conn.preconnected ⟨b,hb⟩ ⟨c,hc⟩
    exact walk w p q hp hq
  · obtain ⟨b⟩ := conn.nonempty
    obtain ⟨p,hp⟩ := component_nonempty G A D hsub ⟨b.val,b.property⟩
    exact ⟨⟨p,hp⟩⟩

/-- After deletion of the root, distinct inactive components have
no edges between their endpoint sets. -/
theorem component_exit
    (sep : ∀ b ∈ D, ∀ c ∈ (univ \ A) \ D, ¬ (G.blockGraph hm).Adj b c)
    {p q : Point G A} (hp : p ∈ component G A D) (hq : q ∉ component G A D)
    (hadj : (graph G A hm o S).Adj p q) : q = none := by
  rcases p with _ | ⟨b,t⟩
  · exact False.elim (root_notMem_component G A D hp)
  rcases q with _ | ⟨c,u⟩
  · rfl
  have hb := (some_mem_component G A D).mp hp
  have hc := mt (some_mem_component G A D).mpr hq
  have hne : b.val ≠ c.val := fun h => hc (h ▸ hb)
  refine False.elim (sep _ hb _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,c.property⟩,hc⟩) ?_)
  exact (adj_iff_endpoint_adj G A hm o S b.property c.property hne).mpr
    ⟨_,_,rfl,rfl,hadj⟩

end MAP.Endpoint
