/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Assignment

/-!
# The assignment when a matching misses only the root

Section 6 of the paper uses the same component count twice. The free
matching assigns every component except the root component. A different
maximum matching can omit a prescribed component, forcing a separator
vertex to have a neighbor outside a tight subfamily.
-/

@[expose] public section
namespace MAP.Matching

open Finset SimpleGraph
open Cslib.Combinatorics.HamiltonianAndGallai

variable {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : Finset (Sym2 V)} {A K F : Finset V} {D H : Finset (Finset V)} {r : V}

/-- In a tight family, an odd component containing a missed vertex
cannot receive an edge from the separator. -/
theorem missed_component_unassigned (hM : IsEdgeMatching G M)
    (hpair : (D : Set (Finset V)).PairwiseDisjoint id)
    (hodd : ∀ L ∈ D, Odd L.card)
    (hexit : ∀ L ∈ D, ∀ v ∈ L, ∀ w, G.Adj v w → w ∉ L → w ∈ A)
    (hcount : 2 * M.card + D.card = Fintype.card V + A.card)
    (hK : K ∈ D) (hr : r ∈ K) (hm : r ∉ matchedFinset M) :
    ∀ a ∈ A, ∀ v ∈ K, s(a,v) ∉ M := by
  obtain ⟨e,he⟩ := witness_bijection hM hpair hodd hexit hcount
  have unique (x : V) (hx : Witness M A K x) :
      (e ⟨K,hK⟩).val = x := by
    have hmem : x ∈ A ∪ (univ \ matchedFinset M) :=
      mem_union.mpr (hx.imp And.left fun h => mem_sdiff.mpr ⟨mem_univ _,h.2⟩)
    obtain ⟨L,hL⟩ := e.surjective ⟨x,hmem⟩
    have hw := he L
    rw [hL] at hw
    have eq : L = ⟨K,hK⟩ := Subtype.ext (Witness.component_unique hM hw hx
      (fun h => hpair L.property hK h))
    rw [← eq, hL]
  intro a ha v hv hav
  have heq : r = a :=
    (unique r (.inr ⟨hr,hm⟩)).symm.trans (unique a (.inl ⟨ha,v,hv,hav⟩))
  exact hm (mem_filter.mpr ⟨mem_univ _,_,hav,Sym2.mem_iff.mpr (.inl heq)⟩)

/-- The near-perfect free matching identifies the separator with all
components except the one containing the root. -/
theorem root_assignment (hM : IsEdgeMatching G M)
    (hpair : (D : Set (Finset V)).PairwiseDisjoint id)
    (hdisj : ∀ L ∈ D, Disjoint A L)
    (hodd : ∀ L ∈ D, Odd L.card)
    (hexit : ∀ L ∈ D, ∀ v ∈ L, ∀ w, G.Adj v w → w ∉ L → w ∈ A)
    (hcount : 2 * M.card + D.card = Fintype.card V + A.card)
    (hone : 2 * M.card + 1 = Fintype.card V)
    (hK : K ∈ D) (hr : r ∈ K) (hm : r ∉ matchedFinset M) :
    ∃ f : ↥A ≃ ↥(D.erase K), ∀ a, ∃ v ∈ (f a).val, s(a.val,v) ∈ M := by
  obtain ⟨f,hi,hf⟩ := separator_assignment hM hpair hdisj hodd hexit hcount
  have hne (a : ↥A) : (f a).val ≠ K := by
    intro heq
    obtain ⟨v,hv,hav⟩ := hf a
    rw [heq] at hv
    exact missed_component_unassigned hM hpair hodd hexit hcount hK hr hm
      a.val a.property v hv hav
  let g : ↥A → ↥(D.erase K) := fun a => ⟨(f a).val, mem_erase.mpr ⟨hne a,(f a).property⟩⟩
  have hg : Function.Bijective g := by
    apply (Fintype.bijective_iff_injective_and_card g).mpr
    constructor
    · intro a b he
      have hv := congrArg Subtype.val he
      exact hi (Subtype.ext hv)
    · rw [Fintype.card_coe,Fintype.card_coe,card_erase_of_mem hK]
      omega
  exact ⟨Equiv.ofBijective g hg,hf⟩

/-- A matching covering all but one vertex attains the largest possible size. -/
theorem near_perfect_edge_max (hM : IsEdgeMatching G M)
    (hone : 2 * M.card + 1 = Fintype.card V) : IsMaxEdgeMatching G M := by
  obtain ⟨N,hN⟩ := exists_isMaxEdgeMatching G
  have hle := card_le_univ (matchedFinset N)
  rw [matchedFinset_card_eq_two_mul hN.1,hN.2] at hle
  exact ⟨hM,le_antisymm (matching_card_le_max G hM) (by omega)⟩

/-- The assignment of the actual Gallai–Edmonds separator from Section 6. -/
theorem gallai_root_assignment (hM : IsEdgeMatching G M)
    (hone : 2 * M.card + 1 = Fintype.card V)
    (hK : K ∈ inducedCompFinsets G (gallaiD G)) (hr : r ∈ K) (hm : r ∉ matchedFinset M) :
    ∃ f : ↥(gallaiA G) ≃ ↥((inducedCompFinsets G (gallaiD G)).erase K),
      ∀ a, ∃ v ∈ (f a).val, s(a.val,v) ∈ M := by
  have ge := edmonds_gallai_decomposition G
  refine root_assignment hM ?_ ?_ (fun L hL => (ge.2.1 L hL).2) ?_ ?_ hone hK hr hm
  · intro L hL N hN hne
    exact inducedCompFinsets_pairwiseDisjoint G _ L hL N hN hne
  · intro L hL
    exact ge.1.1.symm.mono_right (mem_inducedCompFinsets_props G _ hL).subset
  · intro L hL v hv w hvw hw
    have p := mem_inducedCompFinsets_props G _ hL
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, fun hw' => hw (p.closed _ hv _ hw' hvw)⟩,
      v,p.subset hv,hvw.symm⟩
  · rw [(near_perfect_edge_max hM hone).2]
    exact ge.2.2.2

/-- In a subfamily with at least as many components as possible
assigning vertices, the full assignment restricts to a bijection. -/
theorem confined_assignment (hM : IsEdgeMatching G M)
    (f : ↥A ≃ ↥D) (hf : ∀ a, ∃ v ∈ (f a).val, s(a.val,v) ∈ M)
    (hH : H ⊆ D) (hcard : F.card ≤ H.card)
    (hexit : ∀ L ∈ H, ∀ v ∈ L, ∀ a ∈ A, G.Adj a v → a ∈ F) :
    ∃ g : ↥F ≃ ↥H, ∀ a, ∃ v ∈ (g a).val, s(a.val,v) ∈ M := by
  let i : ↥H → ↥D := fun L => ⟨L.val,hH L.property⟩
  have inv (L : ↥H) : ∃ v ∈ L.val, s((f.symm (i L)).val,v) ∈ M := by
    have he := hf (f.symm (i L))
    rw [f.apply_symm_apply] at he
    exact he
  have hmem (L : ↥H) : (f.symm (i L)).val ∈ F := by
    obtain ⟨v,hv,he⟩ := inv L
    exact hexit _ L.property v hv _ (f.symm (i L)).property (G.mem_edgeFinset.mp (hM.1 he))
  let p : ↥H → ↥F := fun L => ⟨(f.symm (i L)).val,hmem L⟩
  have hinj : Function.Injective p := by
    intro L N he
    have hval := congrArg Subtype.val he
    have heq : i L = i N := f.symm.injective (Subtype.ext hval)
    have hLN := congrArg Subtype.val heq
    exact Subtype.ext hLN
  have hb : Function.Bijective p := by
    refine ⟨hinj,?_⟩
    by_contra hn
    have hlt := Fintype.card_lt_of_injective_not_surjective p hinj hn
    rw [Fintype.card_coe,Fintype.card_coe] at hlt
    exact (not_lt_of_ge hcard) hlt
  let e := Equiv.ofBijective p hb
  refine ⟨e.symm,?_⟩
  intro a
  obtain ⟨L,rfl⟩ := e.surjective a
  rw [e.symm_apply_apply]
  exact inv L

/-- No matching edge leaves the union of the subfamily and the vertices
assigned to it. -/
theorem confined_closed (hM : IsEdgeMatching G M)
    (g : ↥F ≃ ↥H) (hg : ∀ a, ∃ v ∈ (g a).val, s(a.val,v) ∈ M)
    (hexit : ∀ L ∈ H, ∀ v ∈ L, ∀ w, G.Adj v w → w ∉ L → w ∈ F) :
    ∀ x ∈ F ∪ H.biUnion id, ∀ y, s(x,y) ∈ M → y ∈ F ∪ H.biUnion id := by
  intro x hx y hxy
  rcases mem_union.mp hx with hx | hx
  · obtain ⟨z,hz,hxz⟩ := hg ⟨x,hx⟩
    have heq : y = z := edgeMatching_eq_of_mk_mem hM hxy hxz
    rw [heq]
    exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨_,(g ⟨x,hx⟩).property,hz⟩))
  · obtain ⟨L,hL,hxL⟩ := mem_biUnion.mp hx
    by_cases hy : y ∈ L
    · exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨_,hL,hy⟩))
    · exact mem_union.mpr (.inl (hexit _ hL x hxL y (G.mem_edgeFinset.mp (hM.1 hxy)) hy))

omit [Fintype V] in
/-- If a matching omits a component K of H, some vertex of F is
assigned outside H whenever |H| ≤ |F|. -/
theorem assignment_outside (f : ↥A ≃ ↥(D.erase K))
    (hf : ∀ a, ∃ v ∈ (f a).val, s(a.val,v) ∈ M)
    (hF : F ⊆ A) (hK : K ∈ H) (hcard : H.card ≤ F.card) :
    ∃ b ∈ F, ∃ L ∈ D, L ∉ H ∧ ∃ z ∈ L, s(b,z) ∈ M := by
  let i : ↥F → ↥A := fun a => ⟨a.val,hF a.property⟩
  have ex : ∃ a : ↥F, (f (i a)).val ∉ H := by
    by_contra h
    have hmem (a : ↥F) : (f (i a)).val ∈ H.erase K := by
      exact mem_erase.mpr ⟨(mem_erase.mp (f (i a)).property).1,
        by_contra fun hn => h ⟨a,hn⟩⟩
    let p : ↥F → ↥(H.erase K) := fun a => ⟨_,hmem a⟩
    have hi : Function.Injective p := by
      intro a b he
      have hv := congrArg Subtype.val he
      have heq : i a = i b := f.injective (Subtype.ext hv)
      have hab := congrArg Subtype.val heq
      exact Subtype.ext hab
    have hle := Fintype.card_le_of_injective p hi
    rw [Fintype.card_coe,Fintype.card_coe] at hle
    have hk := card_erase_add_one hK
    omega
  obtain ⟨a,ha⟩ := ex
  exact ⟨a.val,a.property,_,(mem_erase.mp (f (i a)).property).2,ha,hf (i a)⟩

/-- The edge used to choose the pair to make flexible in Section 6.
The matching witnessing the edge need not be the free matching. -/
theorem gallai_outside_neighbor (hM : IsEdgeMatching G M)
    (hone : 2 * M.card + 1 = Fintype.card V)
    (hF : F ⊆ gallaiA G) (hH : H ⊆ inducedCompFinsets G (gallaiD G))
    (hne : H.Nonempty) (hcard : H.card ≤ F.card) :
    ∃ b ∈ F, ∃ L ∈ inducedCompFinsets G (gallaiD G), L ∉ H ∧
      ∃ z ∈ L, G.Adj b z := by
  obtain ⟨L,hL⟩ := hne
  have h := mem_inducedCompFinsets_props G _ (hH hL)
  obtain ⟨x,hx⟩ := h.nonempty
  obtain ⟨N,hN,hm⟩ := (mem_gallaiD_iff G x).mp (h.subset hx)
  have hc : 2 * N.card + 1 = Fintype.card V := by
    rw [hN.2,← (near_perfect_edge_max hM hone).2]
    exact hone
  obtain ⟨f,hf⟩ := gallai_root_assignment hN.1 hc (hH hL) hx hm
  obtain ⟨b,hb,P,hP,hout,z,hz,hbz⟩ := assignment_outside f hf hF hL hcard
  exact ⟨b,hb,P,hP,hout,z,hz,G.mem_edgeFinset.mp (hN.1.1 hbz)⟩

/-- In a near-perfect matching, the components confined to F are
assigned exactly to F once there are at least |F| of them and they
avoid the missed vertex. In particular their union with F is closed
under the matching. -/
theorem gallai_confined_assignment (hM : IsEdgeMatching G M)
    (hone : 2 * M.card + 1 = Fintype.card V) (hm : r ∉ matchedFinset M)
    (hH : H ⊆ inducedCompFinsets G (gallaiD G))
    (havoid : ∀ L ∈ H, r ∉ L) (hcard : F.card ≤ H.card)
    (hexit : ∀ L ∈ H, ∀ v ∈ L, ∀ w, G.Adj v w → w ∉ L → w ∈ F) :
    H.card = F.card ∧
    (∃ g : ↥F ≃ ↥H, ∀ a, ∃ v ∈ (g a).val, s(a.val,v) ∈ M) ∧
    ∀ x ∈ F ∪ H.biUnion id, ∀ y, s(x,y) ∈ M → y ∈ F ∪ H.biUnion id := by
  have hr := (mem_gallaiD_iff G r).mpr ⟨M,near_perfect_edge_max hM hone,hm⟩
  let R := iterInducedNbh G (gallaiD G) (gallaiD G).card {r}
  have hR : R ∈ inducedCompFinsets G (gallaiD G) := mem_image.mpr ⟨r,hr,rfl⟩
  have hrR : r ∈ R := subset_iterInducedNbh G _ _ _ (mem_singleton_self _)
  have he : H ⊆ (inducedCompFinsets G (gallaiD G)).erase R := by
    intro L hL
    exact mem_erase.mpr ⟨fun h => havoid L hL (h.symm ▸ hrR), hH hL⟩
  obtain ⟨f,hf⟩ := gallai_root_assignment hM hone hR hrR hm
  have hall : ∀ L ∈ H, ∀ v ∈ L, ∀ a ∈ gallaiA G, G.Adj a v → a ∈ F := by
    intro L hL v hv a ha hav
    apply hexit L hL v hv a hav.symm
    exact fun h => (mem_sdiff.mp (mem_filter.mp ha).1).2
      ((mem_inducedCompFinsets_props G _ (hH hL)).subset h)
  obtain ⟨g,hg⟩ := confined_assignment hM f hf he hcard hall
  have hsize := Fintype.card_congr g.symm
  rw [Fintype.card_coe,Fintype.card_coe] at hsize
  exact ⟨hsize,⟨g,hg⟩,confined_closed hM g hg hexit⟩

end MAP.Matching
