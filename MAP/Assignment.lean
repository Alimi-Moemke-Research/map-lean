/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Structure

/-!
# Assigning a separator to odd components

In Lemma 3.1 the Gallai–Edmonds decomposition applies to the graph
without a specified vertex. The counting argument below applies to
the matching of the original graph. It needs only the separator,
its odd components, and equality in the deficiency bound.
-/

@[expose] public section
namespace MAP.Matching

open Finset SimpleGraph
open Cslib.Combinatorics.HamiltonianAndGallai

variable {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : Finset (Sym2 V)} {A K : Finset V} {D : Finset (Finset V)}

/-- A component is witnessed by a separator vertex matched into it
or by a vertex of the component missed by the matching. -/
def Witness (M : Finset (Sym2 V)) (A K : Finset V) (x : V) : Prop :=
  (x ∈ A ∧ ∃ v ∈ K, s(x,v) ∈ M) ∨ (x ∈ K ∧ x ∉ matchedFinset M)

/-- An odd component cannot be covered entirely by internal edges. -/
theorem witness_of_odd (hM : IsEdgeMatching G M) (hodd : Odd K.card)
    (hexit : ∀ v ∈ K, ∀ w, G.Adj v w → w ∉ K → w ∈ A) :
    ∃ x, Witness M A K x := by
  let N := M.filter fun e => ∀ x ∈ e, x ∈ K
  have hsub : matchedFinset N ⊆ K := by
    intro x hx
    obtain ⟨_,e,he,hxe⟩ := mem_filter.mp hx
    exact (mem_filter.mp he).2 x hxe
  have hlt : (matchedFinset N).card < K.card := by
    have hc := card_le_card hsub
    have he := matchedFinset_card_eq_two_mul
      (edgeMatching_subset hM (show N ⊆ M from filter_subset _ _))
    obtain ⟨_,hk⟩ := hodd
    omega
  obtain ⟨v,hv,hmiss⟩ := exists_mem_notMem_of_card_lt_card hlt
  by_cases hm : v ∈ matchedFinset M
  · obtain ⟨_,e,he,hve⟩ := mem_filter.mp hm
    obtain ⟨w,rfl⟩ := Sym2.mem_iff_exists.mp hve
    have hout : w ∉ K := by
      intro hw
      apply hmiss
      refine mem_filter.mpr ⟨mem_univ _,s(v,w),mem_filter.mpr ⟨he,?_⟩,Sym2.mem_mk_left ..⟩
      intro x hx
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact hv
      · exact hw
    have hw := hexit v hv w (G.mem_edgeFinset.mp (hM.1 he)) hout
    exact ⟨w,.inl ⟨hw,v,hv,by rwa [Sym2.eq_swap]⟩⟩
  · exact ⟨v,.inr ⟨hv,hm⟩⟩

/-- Two distinct components cannot use the same witness. -/
theorem Witness.component_unique (hM : IsEdgeMatching G M)
    {K L : Finset V} {x : V} (hK : Witness M A K x) (hL : Witness M A L x)
    (hd : K ≠ L → Disjoint K L) : K = L := by
  by_contra hne
  have hdis := disjoint_left.mp (hd hne)
  rcases hK with ⟨_,u,hu,hu'⟩ | ⟨hu,hu'⟩ <;> rcases hL with ⟨_,v,hv,hv'⟩ | ⟨hv,hv'⟩
  · exact hdis hu ((edgeMatching_eq_of_mk_mem hM hu' hv').symm ▸ hv)
  · exact hv' (mem_filter.mpr ⟨mem_univ _,_,hu',Sym2.mem_mk_left ..⟩)
  · exact hu' (mem_filter.mpr ⟨mem_univ _,_,hv',Sym2.mem_mk_left ..⟩)
  · exact hdis hu hv

/-- Equality in the deficiency count forces every separator vertex and
every missed vertex to witness a different member of the family. -/
theorem witness_bijection (hM : IsEdgeMatching G M)
    (hpair : (D : Set (Finset V)).PairwiseDisjoint id)
    (hodd : ∀ K ∈ D, Odd K.card)
    (hexit : ∀ K ∈ D, ∀ v ∈ K, ∀ w, G.Adj v w → w ∉ K → w ∈ A)
    (hcount : 2 * M.card + D.card = Fintype.card V + A.card) :
    ∃ f : ↥D ≃ ↥(A ∪ (univ \ matchedFinset M)),
      ∀ K, Witness M A K.val (f K).val := by
  let T := A ∪ (univ \ matchedFinset M)
  have ex (K : ↥D) : ∃ x : ↥T, Witness M A K.val x.val := by
    obtain ⟨x,hx⟩ := witness_of_odd hM (hodd _ K.property) (hexit _ K.property)
    refine ⟨⟨x,?_⟩,hx⟩
    exact mem_union.mpr (hx.imp And.left fun h => mem_sdiff.mpr ⟨mem_univ _,h.2⟩)
  choose f hf using ex
  have hinj : Function.Injective f := by
    intro K L he
    have hg := hf K
    rw [he] at hg
    apply Subtype.ext
    apply Witness.component_unique hM hg (hf L)
    exact fun h => hpair K.property L.property h
  have hsurj : Function.Surjective f := by
    by_contra hn
    have hlt := Fintype.card_lt_of_injective_not_surjective f hinj hn
    simp only [Fintype.card_coe] at hlt
    have hu : T.card ≤ A.card + (univ \ matchedFinset M).card := card_union_le _ _
    have hd := card_sdiff_add_card_eq_card (subset_univ (matchedFinset M))
    rw [card_univ, matchedFinset_card_eq_two_mul hM] at hd
    omega
  exact ⟨Equiv.ofBijective f ⟨hinj,hsurj⟩,hf⟩

/-- In a tight family of odd components separated by A, a matching
of the prescribed size sends all of A to distinct components. -/
theorem separator_assignment (hM : IsEdgeMatching G M)
    (hpair : (D : Set (Finset V)).PairwiseDisjoint id)
    (hdisj : ∀ K ∈ D, Disjoint A K)
    (hodd : ∀ K ∈ D, Odd K.card)
    (hexit : ∀ K ∈ D, ∀ v ∈ K, ∀ w, G.Adj v w → w ∉ K → w ∈ A)
    (hcount : 2 * M.card + D.card = Fintype.card V + A.card) :
    ∃ f : ↥A → ↥D, Function.Injective f ∧ ∀ a, ∃ v ∈ (f a).val, s(a.val,v) ∈ M := by
  obtain ⟨e,he⟩ := witness_bijection hM hpair hodd hexit hcount
  let inc : ↥A → ↥(A ∪ (univ \ matchedFinset M)) :=
    fun a => ⟨a.val,mem_union.mpr (.inl a.property)⟩
  refine ⟨fun a => e.symm (inc a),?_,?_⟩
  · intro a b h
    have hval := congrArg Subtype.val (e.symm.injective h)
    exact Subtype.ext hval
  intro a
  have hw := he (e.symm (inc a))
  rw [e.apply_symm_apply] at hw
  rcases hw with ⟨_,h⟩ | ⟨h,_⟩
  · exact h
  · exact False.elim (disjoint_left.mp (hdisj _ (e.symm (inc a)).property) a.property h)

end MAP.Matching
