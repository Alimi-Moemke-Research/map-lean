/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Spec

/-!
# The partition into free pairs and unmatched singletons

Blocks retain their original free labels. The quotient map is computable:
the only search is for the unique free label at a matched vertex.
-/

@[expose] public section
namespace MAP.Network

open Finset Cslib.Multigraph

variable {V F E : Type} (G : Network V F E)

/-- The left summand names genuine pairs, the right unmatched singletons. -/
abbrev Block := F ⊕ {v : V // ∀ f, v ∉ G.free f}

variable [DecidableEq V]

/-- The original vertices represented by one block. -/
def blockVertices : G.Block → Finset V
  | .inl f => (G.free f).toFinset
  | .inr v => {v.val}

@[simp] theorem card_blockVertices_pair (f : F) :
    (G.blockVertices (.inl f)).card = 2 :=
  Sym2.card_toFinset_of_not_isDiag _ (G.free_loopless f)

@[simp] theorem card_blockVertices_singleton (v : {v : V // ∀ f, v ∉ G.free f}) :
    (G.blockVertices (.inr v)).card = 1 :=
  card_singleton _

theorem blockVertices_nonempty (b : G.Block) : (G.blockVertices b).Nonempty := by
  apply card_pos.mp
  cases b <;> simp

variable [Fintype F] (hm : G.FreeMatching)

include hm in
theorem free_unique {v : V} {f g : F} (hf : v ∈ G.free f) (hg : v ∈ G.free g) :
    f = g :=
  card_le_one.mp (hm v) f (mem_incidence.mpr ⟨hf, G.free_loopless f⟩)
    g (mem_incidence.mpr ⟨hg, G.free_loopless g⟩)

include hm in
theorem matched_unique (v : V) (hv : ¬ ∀ f, v ∉ G.free f) :
    ∃! f, f ∈ (univ : Finset F) ∧ v ∈ G.free f := by
  obtain ⟨f,hf⟩ := not_forall.mp hv
  have he := not_not.mp hf
  exact ⟨f, ⟨mem_univ f, he⟩, fun _ hg => G.free_unique hm hg.2 he⟩

/-- Send each vertex to its unique free label, or to its own singleton. -/
def blockOf (v : V) : G.Block :=
  if hv : ∀ f, v ∉ G.free f then .inr ⟨v,hv⟩
  else .inl (Finset.choose (fun f => v ∈ G.free f) univ (G.matched_unique hm v hv))

@[simp] theorem blockOf_eq_pair {v : V} {f : F} :
    G.blockOf hm v = .inl f ↔ v ∈ G.free f := by
  unfold blockOf
  split
  next hv => exact iff_of_false Sum.inr_ne_inl (hv f)
  next hv =>
    have he := (Finset.choose_spec (fun f => v ∈ G.free f) univ
      (G.matched_unique hm v hv)).2
    exact ⟨fun h => (Sum.inl.inj h) ▸ he, fun h => congrArg Sum.inl (G.free_unique hm he h)⟩

@[simp] theorem blockOf_eq_singleton {v : V} {u : {v : V // ∀ f, v ∉ G.free f}} :
    G.blockOf hm v = .inr u ↔ v = u.val := by
  constructor
  · intro h
    unfold blockOf at h
    split at h
    · exact congrArg Subtype.val (Sum.inr.inj h)
    · exact False.elim (Sum.inl_ne_inr h)
  · rintro rfl
    simp [blockOf, u.property]

/-- Every block is precisely the fibre of its identifier. -/
theorem mem_blockVertices {v : V} {b : G.Block} :
    v ∈ G.blockVertices b ↔ G.blockOf hm v = b := by
  cases b <;> simp [blockVertices]

theorem blockOf_surjective : Function.Surjective (G.blockOf hm) := by
  intro b
  obtain ⟨v,hv⟩ := G.blockVertices_nonempty b
  exact ⟨v, (G.mem_blockVertices hm).mp hv⟩

theorem blockOf_free (f : F) : ((G.free f).map (G.blockOf hm)).IsDiag := by
  obtain ⟨a,b,hab⟩ : ∃ a b, G.free f = s(a,b) := by
    obtain ⟨a,b⟩ := G.free f
    exact ⟨a,b,rfl⟩
  rw [hab, Sym2.map_mk, Sym2.mk_isDiag_iff]
  exact ((G.blockOf_eq_pair hm (f := f)).mpr (by rw [hab]; simp)).trans
    ((G.blockOf_eq_pair hm (f := f)).mpr (by rw [hab]; simp)).symm

include hm in
/-- Distinct block identifiers have disjoint vertex sets. -/
theorem disjoint_blockVertices {b c : G.Block} (h : b ≠ c) :
    Disjoint (G.blockVertices b) (G.blockVertices c) := by
  refine disjoint_left.mpr fun _ hb hc => h ?_
  exact ((G.mem_blockVertices hm).mp hb).symm.trans ((G.mem_blockVertices hm).mp hc)

/-- Two distinct vertices belong to the same block iff a free edge joins them. -/
theorem same_block_iff {u v : V} (hne : u ≠ v) :
    G.blockOf hm u = G.blockOf hm v ↔ ∃ f, G.free f = s(u,v) := by
  constructor
  · intro h
    cases hu : G.blockOf hm u with
    | inl f =>
      have hv := h.symm.trans hu
      exact ⟨f, Sym2.eq_of_ne_mem hne ((G.blockOf_eq_pair hm).mp hu)
        ((G.blockOf_eq_pair hm).mp hv) (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)⟩
    | inr w =>
      have hv := h.symm.trans hu
      exact False.elim (hne (((G.blockOf_eq_singleton hm).mp hu).trans
        ((G.blockOf_eq_singleton hm).mp hv).symm))
  · rintro ⟨f,hf⟩
    have hd := G.blockOf_free hm f
    rwa [hf, Sym2.map_mk, Sym2.mk_isDiag_iff] at hd

/-- Only links parallel to free edges disappear from the block graph. -/
theorem blockOf_paid_isDiag_iff (e : E) :
    ((G.paid e).map (G.blockOf hm)).IsDiag ↔ ∃ f, G.free f = G.paid e := by
  obtain ⟨u,v,he⟩ : ∃ u v, G.paid e = s(u,v) := by
    obtain ⟨u,v⟩ := G.paid e
    exact ⟨u,v,rfl⟩
  have hne : u ≠ v := by simpa [he, Sym2.mk_isDiag_iff] using G.paid_loopless e
  rw [he, Sym2.map_mk, Sym2.mk_isDiag_iff, G.same_block_iff hm hne]

variable [Fintype V]

include hm in
theorem card_block_add_free :
    Fintype.card G.Block + Fintype.card F = Fintype.card V := by
  classical
  have h := sum_card_fiberwise_eq_card_filter univ univ (G.blockOf hm)
  have he (b : G.Block) : univ.filter (fun v => G.blockOf hm v = b) = G.blockVertices b := by
    ext v
    simp only [mem_filter, mem_univ, true_and, G.mem_blockVertices hm]
  simp only [he, mem_univ, filter_true, card_univ] at h
  rw [Fintype.sum_sum_type] at h
  simp only [card_blockVertices_pair, card_blockVertices_singleton, sum_const,
    card_univ, smul_eq_mul, mul_one] at h
  rw [Fintype.card_sum]
  omega

include hm in
theorem card_block : Fintype.card G.Block = Fintype.card V - Fintype.card F := by
  have h := G.card_block_add_free hm
  omega

end MAP.Network
