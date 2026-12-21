/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Blocks

/-!
# Relabelling a network

An isomorphism tracks both kinds of edge labels, including parallel copies.
It preserves the blocks formed by the free edges, every cut constraint,
and the excess at each vertex.
-/

@[expose] public section
namespace MAP.Network

open Finset Cslib.Multigraph Cslib.WeightedCut

variable {V F E V' F' E' : Type}

structure Iso (G : Network V F E) (H : Network V' F' E') where
  v : V ≃ V'
  f : F ≃ F'
  e : E ≃ E'
  free : ∀ i, (G.free i).map v = H.free (f i)
  paid : ∀ i, (G.paid i).map v = H.paid (e i)

namespace Iso

variable {G : Network V F E} {H : Network V' F' E'} (a : Iso G H)

/-- Relabel the vertices and both sets of edges in the opposite direction. -/
def symm : Iso H G where
  v := a.v.symm
  f := a.f.symm
  e := a.e.symm
  free i := by
    obtain ⟨i,rfl⟩ := a.f.surjective i
    rw [← a.free, Sym2.map_map, Equiv.symm_comp_self, Equiv.symm_apply_apply]
    simp
  paid i := by
    obtain ⟨i,rfl⟩ := a.e.surjective i
    rw [← a.paid, Sym2.map_map, Equiv.symm_comp_self, Equiv.symm_apply_apply]
    simp

@[simp] theorem symm_v : a.symm.v = a.v.symm := rfl
@[simp] theorem symm_f : a.symm.f = a.f.symm := rfl
@[simp] theorem symm_e : a.symm.e = a.e.symm := rfl
@[simp] theorem symm_symm : a.symm.symm = a := rfl

@[simp] theorem mem_free (u : V) (i : F) : a.v u ∈ H.free (a.f i) ↔ u ∈ G.free i := by
  simp [← a.free, Sym2.mem_map]

@[simp] theorem mem_paid (u : V) (i : E) : a.v u ∈ H.paid (a.e i) ↔ u ∈ G.paid i := by
  simp [← a.paid, Sym2.mem_map]

theorem unmatched (u : V) : (∀ i, u ∉ G.free i) ↔ ∀ i, a.v u ∉ H.free i := by
  rw [← a.f.forall_congr_right]
  simp

/-- Pair identifiers follow their free labels, while singleton identifiers
follow the underlying unmatched vertices. -/
def blockEquiv : G.Block ≃ H.Block :=
  Equiv.sumCongr a.f (a.v.subtypeEquiv a.unmatched)

@[simp] theorem blockEquiv_inl (i : F) :
    a.blockEquiv (.inl i) = .inl (a.f i) := rfl

@[simp] theorem blockEquiv_inr (u : {v : V // ∀ i, v ∉ G.free i}) :
    a.blockEquiv (.inr u) = .inr ⟨a.v u.val, (a.unmatched _).mp u.property⟩ := rfl

@[simp] theorem symm_blockEquiv : a.symm.blockEquiv = a.blockEquiv.symm := by
  ext b
  cases b <;> rfl

section Matching
variable [Fintype F] [Fintype F'] [DecidableEq V] [DecidableEq V']

include a in
theorem freeMatching (hm : G.FreeMatching) : H.FreeMatching := by
  intro v
  obtain ⟨v,rfl⟩ := a.v.surjective v
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨i,rfl⟩ := a.f.surjective i
  obtain ⟨j,rfl⟩ := a.f.surjective j
  exact congrArg a.f (G.free_unique hm ((a.mem_free v i).mp (mem_incidence.mp hi).1)
    ((a.mem_free v j).mp (mem_incidence.mp hj).1))

theorem blockOf (hm : G.FreeMatching) (hm' : H.FreeMatching) (u : V) :
    a.blockEquiv (G.blockOf hm u) = H.blockOf hm' (a.v u) := by
  cases hu : G.blockOf hm u with
  | inl i =>
    exact ((H.blockOf_eq_pair hm').mpr ((a.mem_free _ _).mpr
      ((G.blockOf_eq_pair hm).mp hu))).symm
  | inr w =>
    rw [blockEquiv_inr, eq_comm, H.blockOf_eq_singleton hm']
    exact congrArg a.v ((G.blockOf_eq_singleton hm).mp hu)

end Matching

variable [Fintype V] [Fintype V'] [DecidableEq V] [DecidableEq V']

/-- Both kinds of edge labels cross exactly the corresponding cuts. -/
theorem map_edgeCut {I I' : Type} [Fintype I] [Fintype I']
    {g : I → Sym2 V} {h : I' → Sym2 V'} (b : I ≃ I')
    (he : ∀ i, (g i).map a.v = h (b i)) (S : Finset V) :
    (edgeCut g S).map b.toEmbedding = edgeCut h (S.map a.v.toEmbedding) := by
  ext j
  obtain ⟨i,rfl⟩ := b.surjective j
  rw [mem_map_equiv,Equiv.symm_apply_apply,mem_edgeCut,mem_edgeCut,← he]
  constructor
  · rintro ⟨u,hu,v,hv,h⟩
    exact ⟨a.v u, by simpa [mem_map_equiv] using hu, a.v v,
      by simpa [mem_map_equiv] using hv, by rw [h,Sym2.map_mk]⟩
  · rintro ⟨u,hu,v,hv,h⟩
    obtain ⟨u,rfl⟩ := a.v.surjective u
    obtain ⟨v,rfl⟩ := a.v.surjective v
    exact ⟨u, by simpa [mem_map_equiv] using hu, v, by simpa [mem_map_equiv] using hv,
      Sym2.map.injective a.v.injective (by rw [Sym2.map_mk,h])⟩

omit [DecidableEq V] [DecidableEq V'] in
private theorem preimage_cut {T : Finset V'} (hT : IsNonTrivialCut T) :
    ∃ S : Finset V, IsNonTrivialCut S ∧ S.map a.v.toEmbedding = T := by
  let S := T.map a.v.symm.toEmbedding
  have he : S.map a.v.toEmbedding = T := by
    ext u
    simp [S,mem_map_equiv]
  refine ⟨S,⟨map_nonempty.mpr hT.1,fun hs => hT.2 ?_⟩,he⟩
  rw [← he,hs,map_univ_equiv]

variable [Fintype F] [Fintype F'] [Fintype E] [Fintype E']

theorem cut_value (x : E → ℝ) (S : Finset V) :
    ((edgeCut H.free (S.map a.v.toEmbedding)).card : ℝ) +
      (∑ e ∈ edgeCut H.paid (S.map a.v.toEmbedding), (x ∘ a.e.symm) e) =
      ((edgeCut G.free S).card : ℝ) + ∑ e ∈ edgeCut G.paid S, x e := by
  rw [← a.map_edgeCut a.f a.free, ← a.map_edgeCut a.e a.paid, card_map, sum_map]
  simp

theorem excess (x : E → ℝ) (u : V) :
    H.excess (x ∘ a.e.symm) (a.v u) = G.excess x u := by
  unfold Network.excess
  simpa using congrArg (fun t : ℝ => t - 2) (a.cut_value x {u})

theorem cutBounds {x : E → ℝ} (hx : G.CutBounds x) : H.CutBounds (x ∘ a.e.symm) := by
  intro T hT
  obtain ⟨S,hS,rfl⟩ := a.preimage_cut hT
  rw [a.cut_value]
  exact hx S hS

theorem lpFeasible {x : E → ℝ} (hx : G.LPFeasible x) : H.LPFeasible (x ∘ a.e.symm) :=
  ⟨fun i => hx.1 (a.e.symm i), a.cutBounds hx.2⟩

variable [DecidableEq E] [DecidableEq E']

theorem feasible {P : Finset E} (hp : G.Feasible P) :
    H.Feasible (P.map a.e.toEmbedding) := by
  intro T hT
  obtain ⟨S,hS,rfl⟩ := a.preimage_cut hT
  rw [← a.map_edgeCut a.f a.free, ← a.map_edgeCut a.e a.paid, ← map_inter, card_map, card_map]
  exact hp S hS

include a in
theorem isInstance (h : G.IsInstance) : H.IsInstance := by
  refine ⟨?_,a.freeMatching h.2.1,?_⟩
  · rw [← Fintype.card_congr a.v]
    exact h.1
  · simpa only [map_univ_equiv] using a.feasible h.2.2

end Iso
end MAP.Network
