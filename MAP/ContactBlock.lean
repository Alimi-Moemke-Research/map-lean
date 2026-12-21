/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Endpoint
public import MAP.Contraction

/-!
# Paid contacts of an inactive component

A contact is an original paid label, so that parallel links remain
distinct. Its block is the unique endpoint in the component. When every
exit leads to the active set, contacts are exactly the labels of links
between the root and this component.
-/

@[expose] public section
namespace MAP.Endpoint

open Finset Cslib.Multigraph MAP.Contraction

variable {V F E : Type} (G : Network V F E) (A : Finset G.Block)
    [DecidableEq V] [DecidableEq F] [Fintype F] (hm : G.FreeMatching)
    (D : Finset G.Block) [Fintype V] [Fintype E]

omit [DecidableEq F] [Fintype V] [Fintype E] in
/-- Every label with endpoints in distinct blocks represents their adjacency. -/
theorem blockGraph_adj_iff {b a : G.Block} :
    (G.blockGraph hm).Adj b a ↔
      b ≠ a ∧ ∃ e, (G.paid e).map (G.blockOf hm) = s(b,a) := by
  rw [Network.blockGraph,toSimpleGraph_adj]
  constructor
  · rintro ⟨hne,e,he⟩
    exact ⟨hne,e.val,he⟩
  · rintro ⟨hne,e,he⟩
    exact ⟨hne,⟨e,by rwa [he,Sym2.mk_isDiag_iff]⟩,he⟩

/-- All paid labels of the cut of D, indexed by the current active set. -/
abbrev Contact (G : Network V F E) (_A : Finset G.Block)
    (hm : G.FreeMatching) (D : Finset G.Block) :=
  ↥(edgeCut G.paid (lift (G.blockOf hm) D))

theorem contact_unique (c : Contact G A hm D) :
    ∃! b, b ∈ D ∧ b ∈ (G.paid c.val).map (G.blockOf hm) := by
  have hc := (mem_cut_lift G.paid (G.blockOf hm) D).mp c.property
  obtain ⟨b,hb,a,ha,he⟩ := mem_edgeCut.mp hc
  change (G.paid c.val).map (G.blockOf hm) = s(b,a) at he
  rw [he]
  refine ⟨b,⟨hb,Sym2.mem_mk_left ..⟩,?_⟩
  rintro d ⟨hd,hd'⟩
  exact (Sym2.mem_iff.mp hd').resolve_right (fun h => (mem_compl.mp ha) (h ▸ hd))

/-- The block of a contact on the inactive side of the cut. -/
def block (c : Contact G A hm D) : G.Block :=
  D.choose (fun b => b ∈ (G.paid c.val).map (G.blockOf hm)) (contact_unique G A hm D c)

theorem block_mem (c : Contact G A hm D) : block G A hm D c ∈ D :=
  (choose_spec (fun b => b ∈ (G.paid c.val).map (G.blockOf hm)) D
    (contact_unique G A hm D c)).1

theorem block_eq (c : Contact G A hm D) {b : G.Block} (hb : b ∈ D)
    (he : b ∈ (G.paid c.val).map (G.blockOf hm)) : block G A hm D c = b :=
  (contact_unique G A hm D c).unique (choose_spec _ _ (contact_unique G A hm D c)) ⟨hb,he⟩

/-- A nonempty proper inactive shore has at least two contact labels. -/
theorem contact_nontrivial [DecidableEq E] (hfull : G.Feasible univ) (hA : A.Nonempty) (hD : D.Nonempty)
    (hsub : D ⊆ univ \ A) : Nontrivial (Contact G A hm D) := by
  obtain ⟨a,ha⟩ := hA
  have hn : D ≠ univ := fun h =>
    (mem_sdiff.mp (hsub (show a ∈ D by rw [h]; exact mem_univ _))).2 ha
  have h := G.block_cut_card hm hfull (S := D) ⟨hD,hn⟩
  rw [card_edgeCut] at h
  apply Fintype.one_lt_card_iff_nontrivial.mp
  change 1 < Fintype.card ↥(edgeCut G.paid (lift (G.blockOf hm) D))
  rw [Fintype.card_coe]
  exact h

private theorem contact_label {b a : G.Block}
    (hb : b ∈ D) (hout : a ∉ D) (hadj : (G.blockGraph hm).Adj b a) :
    ∃ c : Contact G A hm D, block G A hm D c = b ∧
      (G.paid c.val).map (G.blockOf hm) = s(b,a) := by
  obtain ⟨_,e,he⟩ := (blockGraph_adj_iff G hm).mp hadj
  have hc := (mem_cut_lift G.paid (G.blockOf hm) D (i := e)).mpr
    (mem_edgeCut.mpr ⟨b,hb,a,mem_compl.mpr hout,he⟩)
  refine ⟨⟨e,hc⟩,block_eq G A hm D _ hb ?_,he⟩
  change b ∈ (G.paid e).map (G.blockOf hm)
  rw [he]
  exact Sym2.mem_mk_left ..

/-- Every exit from D is witnessed by a contact at its endpoint in D. -/
theorem contact_of_exit {b a : G.Block}
    (hb : b ∈ D) (ha : a ∉ D) (hadj : (G.blockGraph hm).Adj b a) :
    ∃ c : Contact G A hm D, block G A hm D c = b := by
  obtain ⟨c,hc,_⟩ := contact_label G A hm D hb ha hadj
  exact ⟨c,hc⟩

/-- Every adjacency from the component to an active block has a contact. -/
theorem contact_of_adj (hsub : D ⊆ univ \ A) {b a : G.Block}
    (hb : b ∈ D) (ha : a ∈ A) (hadj : (G.blockGraph hm).Adj b a) :
    ∃ c : Contact G A hm D, block G A hm D c = b ∧
      (G.paid c.val).map (G.blockOf hm) = s(b,a) :=
  contact_label G A hm D hb (fun h => (mem_sdiff.mp (hsub h)).2 ha) hadj

variable (o : Orientation G) (S : Finset F)

/-- If every exit of D leads into A, each contact is available at the root,
even without using any flexible attachment. -/
theorem link_of_contact (hsub : D ⊆ univ \ A)
    (hclosed : ∀ b ∈ D, ∀ a, (G.blockGraph hm).Adj b a → a ∉ D → a ∈ A)
    (c : Contact G A hm D) :
    ∃ p, tag G A p = some (block G A hm D c) ∧ Link G A hm o S none p c.val := by
  obtain ⟨x,hx,y,hy,he⟩ := mem_edgeCut.mp c.property
  have hxD := (mem_lift (G.blockOf hm)).mp hx
  have hyD : G.blockOf hm y ∉ D :=
    fun h => (mem_compl.mp hy) ((mem_lift (G.blockOf hm)).mpr h)
  have hxA := (mem_sdiff.mp (hsub hxD)).2
  have hadj : (G.blockGraph hm).Adj (G.blockOf hm x) (G.blockOf hm y) :=
    (blockGraph_adj_iff G hm).mpr
      ⟨fun h => hyD (h ▸ hxD),c.val,by rw [he,Sym2.map_mk]⟩
  have hyA := hclosed _ hxD _ hadj hyD
  have hx' := block_eq G A hm D c hxD (by rw [he,Sym2.map_mk]; exact Sym2.mem_mk_left ..)
  have ht : tag G A (Endpoint.project G A hm o x) = some (G.blockOf hm x) := by
    rw [tag_project,ite_eq_right hxA]
  refine ⟨Endpoint.project G A hm o x,by rw [ht,hx'],?_,y,x,he.trans Sym2.eq_swap,
    ?_,⟨rfl,.inl rfl⟩⟩
  · rw [ht]
    exact nofun
  · rw [Admits,(project_none G A hm o).mpr hyA]
    exact ⟨rfl,.inl rfl⟩

/-- All realizations of a contact at the root determine the same block.
This also recovers the original label from a root link into D. -/
theorem contact_of_link (hsub : D ⊆ univ \ A) {p : Point G A} {e : E} {b : G.Block}
    (h : Link G A hm o S none p e) (ht : tag G A p = some b) (hb : b ∈ D) :
    ∃ c : Contact G A hm D, c.val = e ∧ block G A hm D c = b := by
  obtain ⟨_,x,y,he,hx,hy⟩ := h
  have hxA : G.blockOf hm x ∈ A := by
    by_contra hn
    have hh := hx.1
    rw [tag_project,ite_eq_right hn] at hh
    contradiction
  have hyb : G.blockOf hm y = b := by
    have hh := hy.1
    rw [ht,tag_project] at hh
    split at hh
    · contradiction
    exact (Option.some.inj hh).symm
  have hxD : G.blockOf hm x ∉ D := fun h => (mem_sdiff.mp (hsub h)).2 hxA
  have hc : e ∈ edgeCut G.paid (lift (G.blockOf hm) D) :=
    mem_edgeCut.mpr ⟨y,(mem_lift _).mpr (hyb.symm ▸ hb),x,
      mem_compl.mpr (fun h => hxD ((mem_lift _).mp h)),he.trans Sym2.eq_swap⟩
  refine ⟨⟨e,hc⟩,rfl,block_eq G A hm D _ hb ?_⟩
  change b ∈ (G.paid e).map (G.blockOf hm)
  rw [he,Sym2.map_mk,hyb]
  exact Sym2.mem_mk_right ..

/-- Specialization to the separation property of an inactive component. -/
theorem link_of_contact_component (hsub : D ⊆ univ \ A)
    (dsep : ∀ b ∈ D, ∀ a ∈ (univ \ A) \ D, ¬ (G.blockGraph hm).Adj b a)
    (c : Contact G A hm D) :
    ∃ p, tag G A p = some (block G A hm D c) ∧ Link G A hm o S none p c.val := by
  refine link_of_contact G A hm D o S hsub ?_ c
  intro b hb a hadj haD
  by_contra haA
  exact dsep b hb a (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,haA⟩,haD⟩) hadj

end MAP.Endpoint
