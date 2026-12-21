/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Contraction

/-!
# Inactive components in the true-twin expansion

Each block has at least one representative. A connected set of blocks
therefore lifts to a connected set of representatives, even inside a
previously chosen component. Distinct inactive components stay separate.
-/

@[expose] public section
open Finset SimpleGraph MAP.Contraction

namespace MAP.Twins

variable {U W : Type} {K : SimpleGraph U} {G : SimpleGraph W} {π : U → W}

/-- Choose a representative of every vertex, then connect each twin to
its chosen representative inside the fiber. -/
theorem connected_pullback (hπ : Function.Surjective π)
    (hadj : ∀ a b, K.Adj a b ↔ a ≠ b ∧ (π a = π b ∨ G.Adj (π a) (π b)))
    (conn : G.Connected) : K.Connected := by
  obtain ⟨f,hf⟩ := hπ.hasRightInverse
  let g : G →g K := {
    toFun := f
    map_rel' := by
      intro x y he
      refine (hadj _ _).mpr ⟨fun h => he.ne (hf.injective h),Or.inr ?_⟩
      rwa [hf x,hf y] }
  have reach (x : U) : K.Reachable x (g (π x)) := by
    by_cases h : x = f (π x)
    · exact (show x = g (π x) from h) ▸ Reachable.rfl
    · exact ((hadj _ _).mpr ⟨h,Or.inl (hf _).symm⟩).reachable
  exact { nonempty := conn.nonempty.map f
          preconnected := fun x y => (reach x).trans
            (((conn.preconnected (π x) (π y)).map g).trans (reach y).symm) }

variable [Fintype U] [DecidableEq W] {D R : Finset W}

/-- Connectivity lifts as soon as every vertex of the selected set has
a representative in the given domain. -/
theorem connected_lift (hπ : ∀ w ∈ R, ∃ u, π u = w)
    (hadj : ∀ a b, K.Adj a b ↔ a ≠ b ∧ (π a = π b ∨ G.Adj (π a) (π b)))
    (conn : (G.induce (R : Set W)).Connected) :
    (K.induce (lift π R : Set U)).Connected := by
  let q : ↥(lift π R : Set U) → ↥(R : Set W) := fun x =>
    ⟨π x.val,(mem_lift π).mp x.property⟩
  refine connected_pullback (π := q) ?_ ?_ conn
  · intro w
    obtain ⟨u,hu⟩ := hπ w.val w.property
    exact ⟨⟨u,(mem_lift π).mpr (hu.symm ▸ w.property)⟩,Subtype.ext hu⟩
  · intro a b
    change K.Adj a.val b.val ↔ a ≠ b ∧ (q a = q b ∨ G.Adj (π a.val) (π b.val))
    rw [hadj,Subtype.val_inj.ne,← Subtype.val_inj (a := q a)]

/-- Connectivity of a set of representatives in the induced graph on
the representatives of a larger set. -/
theorem connected_lift_inside (hπ : Function.Surjective π)
    (hadj : ∀ a b, K.Adj a b ↔ a ≠ b ∧ (π a = π b ∨ G.Adj (π a) (π b)))
    (hR : R ⊆ D) (conn : (G.induce (R : Set W)).Connected) :
    ((K.induce (lift π D : Set U)).induce
      (lift (fun u : (lift π D : Set U) => π u.val) R : Set (lift π D : Set U))).Connected := by
  refine connected_lift ?_ ?_ conn
  · intro w hw
    obtain ⟨u,rfl⟩ := hπ w
    exact ⟨⟨u,(mem_lift π).mpr (hR hw)⟩,rfl⟩
  · intro a b
    change K.Adj a.val b.val ↔ _
    rw [hadj,Subtype.val_inj.ne]

end MAP.Twins

namespace MAP.Network

variable {V F E U : Type} [Fintype F] [Fintype V] [DecidableEq V] [DecidableEq F]
    (N : Network V F E) (hm : N.FreeMatching) {A D : Finset N.Block}

/-- View an actual connected component of the inactive graph as a set
of block identifiers in the original block graph. -/
theorem inactive_component {b : N.Block} (hb : b ∉ A) :
    ∃ D : Finset N.Block, b ∈ D ∧ D ⊆ univ \ A ∧
      (∀ x ∈ D, ∀ y ∈ (univ \ A) \ D, ¬ (N.blockGraph hm).Adj x y) ∧
      ((N.blockGraph hm).induce (D : Set N.Block)).Connected := by
  classical
  let I := univ \ A
  let G := (N.blockGraph hm).induce (I : Set N.Block)
  let c := G.connectedComponentMk ⟨b,mem_sdiff.mpr ⟨mem_univ _,hb⟩⟩
  let D := univ.filter (fun x => ∃ h : x ∈ I, (⟨x,h⟩ : (I : Set N.Block)) ∈ c.supp)
  have mem (x : N.Block) : x ∈ D ↔ ∃ h : x ∈ I, (⟨x,h⟩ : (I : Set N.Block)) ∈ c.supp :=
    mem_filter.trans (and_iff_right (mem_univ _))
  refine ⟨D,(mem b).mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hb⟩,rfl⟩,?_,?_,?_⟩
  · intro x hx
    exact ((mem x).mp hx).choose
  · intro x hx y hy he
    obtain ⟨hi,hx⟩ := (mem x).mp hx
    obtain ⟨hj,hy⟩ := mem_sdiff.mp hy
    exact hy ((mem y).mpr ⟨hj,c.mem_supp_of_adj_mem_supp hx he⟩)
  · let f : c.toSimpleGraph →g (N.blockGraph hm).induce (D : Set N.Block) := {
      toFun := fun x => ⟨x.val.val,(mem _).mpr ⟨x.val.property,x.property⟩⟩
      map_rel' := fun h => h }
    refine c.connected_toSimpleGraph.map f ?_
    intro x
    obtain ⟨hi,hx⟩ := (mem _).mp x.property
    exact ⟨⟨⟨x.val,hi⟩,hx⟩,rfl⟩

variable [Fintype U] [DecidableEq U] {π : U → N.Block} {K : SimpleGraph U}

/-- The lift of an inactive block component has the containment,
separation and connectivity required by Lemma 4.4. -/
theorem block_component (hπ : Function.Surjective π)
    (hadj : ∀ a b, K.Adj a b ↔ a ≠ b ∧ (π a = π b ∨ (N.blockGraph hm).Adj (π a) (π b)))
    (hD : D ⊆ univ \ A)
    (dsep : ∀ x ∈ D, ∀ y ∈ (univ \ A) \ D, ¬ (N.blockGraph hm).Adj x y)
    (dconn : ((N.blockGraph hm).induce (D : Set N.Block)).Connected) :
    lift π D ⊆ univ.filter (fun u => π u ∉ A) ∧
    (∀ x ∈ lift π D, ∀ y ∈ univ.filter (fun u => π u ∉ A) \ lift π D, ¬ K.Adj x y) ∧
    (K.induce (lift π D : Set U)).Connected := by
  refine ⟨?_,?_,Twins.connected_lift (fun b _ => hπ b) hadj dconn⟩
  · exact fun _ hx =>
      mem_filter.mpr ⟨mem_univ _,(mem_sdiff.mp (hD ((mem_lift π).mp hx))).2⟩
  · intro x hx y hy he
    have hxD := (mem_lift π).mp hx
    obtain ⟨hyS,hyC⟩ := mem_sdiff.mp hy
    have hyD : π y ∉ D := fun h => hyC ((mem_lift π).mpr h)
    rcases ((hadj _ _).mp he).2 with h | h
    · exact hyD (h ▸ hxD)
    · exact dsep _ hxD _ (mem_sdiff.mpr
        ⟨mem_sdiff.mpr ⟨mem_univ _,(mem_filter.mp hyS).2⟩,hyD⟩) h

end MAP.Network
