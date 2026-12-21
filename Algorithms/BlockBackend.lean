/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Input
public import MAP.ContactBlock
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Computing the block graph from labelled edge tables

Use the first endpoint of each free edge as the name of its block.
An unmatched vertex keeps its own name. Projecting each paid edge then
gives a raw graph whose induced simple graph discards loops and identifies
parallel adjacencies. The original table retains all label information.
-/

@[expose] public section
namespace MAP.Backend

open Cslib.Complexity Turing.MultiTapeTM

variable (I : Input)

/-- Find a free row containing v and return its first endpoint. -/
def blockName (v : ℕ) : ℕ :=
  ((I.2.1.filter fun f => decide (v = f.2.1 ∨ v = f.2.2)).map fun f => f.2.1).headD v

/-- Raw graph on block names. Repeated names in the declaration list
are identified when the vertex subtype is formed. -/
def blockGraph : Cslib.Complexity.Graph :=
  ⟨I.1.map (blockName I), I.2.2.map fun e => (blockName I e.2.1,blockName I e.2.2)⟩

@[fun_prop] theorem blockName_polytime :
    ComputableInPolyTime (fun p : Input × ℕ => blockName p.1 p.2)
      (encProd encInput encNat) encNat := by
  unfold blockName
  fun_prop

@[fun_prop] theorem blockGraph_polytime :
    ComputableInPolyTime blockGraph encInput encGraph := by
  unfold blockGraph
  fun_prop

variable (h : Valid I) (hm : (network I h).FreeMatching)

/-- The vertex chosen to name a block belongs to that block. -/
def representative : (network I h).Block → Vtx I
  | .inl f => ⟨f.val.2.1,(h.1.2 _ f.property).1⟩
  | .inr v => v.val

@[simp] theorem blockOf_representative (b : (network I h).Block) :
    (network I h).blockOf hm (representative I h b) = b := by
  cases b with
  | inl f =>
    exact ((network I h).blockOf_eq_pair hm).mpr
      ((mem_endpoints h.1 f _).mpr (.inl rfl))
  | inr v => exact ((network I h).blockOf_eq_singleton hm).mpr rfl

include hm in
theorem representative_injective :
    Function.Injective (fun b => (representative I h b).val) := by
  intro b c he
  have he' : representative I h b = representative I h c := Subtype.ext he
  exact (blockOf_representative I h hm b).symm.trans
    ((congrArg ((network I h).blockOf hm) he').trans (blockOf_representative I h hm c))

private theorem headD_unique {xs : List ℕ} {a : ℕ} (ha : a ∈ xs)
    (hu : ∀ b ∈ xs, b = a) (v : ℕ) : xs.headD v = a := by
  cases xs with
  | nil => contradiction
  | cons _ _ => exact hu _ List.mem_cons_self

/-- On instances with a free matching, every free row found by the
search has to be the unique free row at the queried vertex. -/
theorem blockName_spec (v : Vtx I) :
    blockName I v.val = (representative I h ((network I h).blockOf hm v)).val := by
  let xs := (I.2.1.filter fun f => decide (v.val = f.2.1 ∨ v.val = f.2.2)).map fun f => f.2.1
  have mem (a : ℕ) : a ∈ xs ↔ ∃ f : Entry I.2.1, v ∈ (network I h).free f ∧ f.val.2.1 = a := by
    simp only [xs,List.mem_map,List.mem_filter,decide_eq_true_eq]
    constructor
    · rintro ⟨f,⟨hf,hv⟩,rfl⟩
      exact ⟨⟨f,hf⟩,(mem_endpoints h.1 _ _).mpr hv,rfl⟩
    · rintro ⟨f,hv,rfl⟩
      exact ⟨f.val,⟨f.property,(mem_endpoints h.1 _ _).mp hv⟩,rfl⟩
  change xs.headD v.val = _
  cases hb : (network I h).blockOf hm v with
  | inl f =>
    have hv := ((network I h).blockOf_eq_pair hm).mp hb
    refine headD_unique ((mem _).mpr ⟨f,hv,rfl⟩) ?_ _
    intro a ha
    obtain ⟨g,hg,rfl⟩ := (mem a).mp ha
    rw [(network I h).free_unique hm hg hv]
  | inr w =>
    have hv := ((network I h).blockOf_eq_singleton hm).mp hb
    have he : xs = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro a ha
      obtain ⟨f,hf,_⟩ := (mem a).mp ha
      exact w.property f (hv ▸ hf)
    rw [he]
    exact congrArg Subtype.val hv

include hm in
theorem mem_blockGraph_vertices (i : ℕ) :
    i ∈ (blockGraph I).vertices ↔ ∃ b, (representative I h b).val = i := by
  change i ∈ I.1.map (blockName I) ↔ _
  rw [List.mem_map]
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨_,(blockName_spec I h hm ⟨v,hv⟩).symm⟩
  · rintro ⟨b,rfl⟩
    exact ⟨_,(representative I h b).property,by rw [blockName_spec I h hm,
      blockOf_representative]⟩

/-- Decoding uses the vertex of the given name and takes its free block. -/
def blockEquiv : {i // i ∈ (blockGraph I).vertices} ≃ (network I h).Block where
  toFun i := (network I h).blockOf hm ⟨i.val,by
    obtain ⟨b,hb⟩ := (mem_blockGraph_vertices I h hm _).mp i.property
    rw [← hb]
    exact (representative I h b).property⟩
  invFun b := ⟨_,(mem_blockGraph_vertices I h hm _).mpr ⟨b,rfl⟩⟩
  left_inv := by
    intro i
    obtain ⟨b,hb⟩ := (mem_blockGraph_vertices I h hm _).mp i.property
    apply Subtype.ext
    have he (v : Vtx I) (hv : v.val = i.val) :
        (representative I h ((network I h).blockOf hm v)).val = i.val := by
      rw [show v = representative I h b from Subtype.ext (hv.trans hb.symm),
        blockOf_representative,hb]
    exact he _ rfl
  right_inv := blockOf_representative I h hm

@[simp] theorem blockEquiv_symm_val (b : (network I h).Block) :
    ((blockEquiv I h hm).symm b).val = (representative I h b).val := rfl

/-- Each paid row maps to precisely the pair of names of its endpoint
blocks, including paid labels that become loops. -/
theorem blockName_paid (e : Entry I.2.2) :
    (((network I h).paid e).map ((network I h).blockOf hm)).map
      (fun b => (representative I h b).val) =
        s(blockName I e.val.2.1,blockName I e.val.2.2) := by
  let x : Vtx I := ⟨e.val.2.1,(h.2.2 _ e.property).1⟩
  let y : Vtx I := ⟨e.val.2.2,(h.2.2 _ e.property).2.1⟩
  change (s(x,y).map ((network I h).blockOf hm)).map
    (fun b => (representative I h b).val) = s(blockName I x.val,blockName I y.val)
  rw [Sym2.map_mk,Sym2.map_mk,blockName_spec I h hm,blockName_spec I h hm]

private theorem raw_edge_iff (u v : ℕ) :
    ((u,v) ∈ (blockGraph I).edges ∨ (v,u) ∈ (blockGraph I).edges) ↔
      ∃ e : Entry I.2.2, s(blockName I e.val.2.1,blockName I e.val.2.2) = s(u,v) := by
  simp only [blockGraph,List.mem_map,Prod.mk.injEq,Sym2.eq_iff]
  constructor
  · rintro (⟨e,he,h⟩ | ⟨e,he,h⟩)
    · exact ⟨⟨e,he⟩,.inl h⟩
    · exact ⟨⟨e,he⟩,.inr h⟩
  · rintro ⟨e,h | h⟩
    · exact .inl ⟨e.val,e.property,h⟩
    · exact .inr ⟨e.val,e.property,h⟩

/-- Adjacency of two encoded blocks is exactly their adjacency in
the simple graph of contracted paid labels. -/
theorem blockGraph_adj (b c : (network I h).Block) :
    (blockGraph I).induced.Adj ((blockEquiv I h hm).symm b) ((blockEquiv I h hm).symm c) ↔
      ((network I h).blockGraph hm).Adj b c := by
  rw [Cslib.Complexity.Graph.induced_adj,Cslib.Complexity.Graph.toSimpleGraph_adj,
    blockEquiv_symm_val,blockEquiv_symm_val,raw_edge_iff,MAP.Endpoint.blockGraph_adj_iff]
  refine and_congr (representative_injective I h hm).ne_iff (exists_congr fun e => ?_)
  rw [← blockName_paid I h hm e]
  have hi := Sym2.map.injective (representative_injective I h hm)
  exact ⟨fun h => hi (by rw [Sym2.map_mk]; exact h),
    fun he => by rw [he,Sym2.map_mk]⟩

theorem blockEquiv_adj (u v : {i // i ∈ (blockGraph I).vertices}) :
    (blockGraph I).induced.Adj u v ↔
      ((network I h).blockGraph hm).Adj (blockEquiv I h hm u) (blockEquiv I h hm v) := by
  rw [← blockGraph_adj,Equiv.symm_apply_apply,Equiv.symm_apply_apply]

/-- The complete correctness certificate for the raw block graph. -/
def blockIso : (blockGraph I).induced ≃g (network I h).blockGraph hm where
  toEquiv := blockEquiv I h hm
  map_rel_iff' := fun {u v} => (blockEquiv_adj I h hm u v).symm

theorem blockName_mem (v : Vtx I) :
    blockName I v.val ∈ (blockGraph I).vertices :=
  List.mem_map.mpr ⟨v.val,v.property,rfl⟩

/-- Decoding the computed name of v gives the block containing v. -/
@[simp] theorem blockEquiv_blockName (v : Vtx I) :
    blockEquiv I h hm ⟨blockName I v.val,blockName_mem I v⟩ =
      (network I h).blockOf hm v := by
  apply (blockEquiv I h hm).eq_symm_apply.mp
  exact Subtype.ext (blockName_spec I h hm v)

@[simp] theorem representative_blockEquiv (i : {j // j ∈ (blockGraph I).vertices}) :
    (representative I h (blockEquiv I h hm i)).val = i.val :=
  congrArg Subtype.val ((blockEquiv I h hm).symm_apply_apply i)

end MAP.Backend
