/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.FirstCycleCount
public import MAP.FirstCycleGraph
public import MAP.Protection
public import MAP.OddEar

/-!
# The first alternating cycle in Appendix A

Activate the free blocks in the component of a specified link and buy
one label for each edge of the second matching there. The two matchings
have the same cut parity on that component, so no additional free label
has to be designated for repair.
-/

@[expose] public section
namespace MAP.Network

open Finset MAP.FirstCycle MAP.Matching Cslib.Multigraph MAP.EvenCuts
open Cslib.Combinatorics.HamiltonianAndGallai

variable {V F E : Type} [DecidableEq V] [Fintype F] (G : Network V F E)

/-- The free labels incident to the component. -/
def cycleFree (C : Finset V) : Finset F :=
  univ.filter (fun f => ∃ v ∈ C, v ∈ G.free f)

variable [Fintype V] {G} {N : Finset (Sym2 V)} {x y u v : V} {e : E}
    {C : Finset V} (hm : G.FreeMatching) (hfull : ∀ v, ∃ f, v ∈ G.free f)

include hm hfull in
private theorem cycleFree_covers :
    Covers G.free (G.cycleFree (G.cyclePart N x)) (G.cyclePart N x) := by
  constructor
  · intro f hf v hv
    obtain ⟨_,u,hu,hu'⟩ := mem_filter.mp hf
    exact cycle_free_closed hu hu' hv
  · intro v hv
    obtain ⟨f,hf⟩ := hfull v
    exact ⟨f,⟨mem_filter.mpr ⟨mem_univ _,v,hv,hf⟩,hf⟩,
      fun _ hh => G.free_unique hm hh.2 hf⟩

variable [DecidableEq F]

include hfull in
omit [Fintype V] in
theorem cycleFree_image :
    (G.cycleFree C).image Sum.inl = C.image (G.blockOf hm) := by
  ext b
  constructor
  · intro hb
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hb
    obtain ⟨_,v,hv,hf⟩ := mem_filter.mp hf
    exact mem_image.mpr ⟨v,hv,(G.blockOf_eq_pair hm).mpr hf⟩
  · intro hb
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
    obtain ⟨f,hf⟩ := hfull v
    exact mem_image.mpr ⟨f,mem_filter.mpr ⟨mem_univ _,v,hv,hf⟩,
      ((G.blockOf_eq_pair hm).mpr hf).symm⟩

theorem block_mem_cycle_image :
    G.blockOf hm v ∈ (G.cyclePart N x).image (G.blockOf hm) ↔ v ∈ G.cyclePart N x := by
  constructor
  · intro hv
    obtain ⟨u,hu,he⟩ := mem_image.mp hv
    by_cases h : u = v
    · exact h ▸ hu
    obtain ⟨f,hf⟩ := (G.same_block_iff hm h).mp he
    exact cyclePart_closed hu (cycle_free_adj hf)
  exact fun hv => mem_image_of_mem _ hv

variable [Fintype E] {P : Finset E}
    (hn : IsEdgeMatching G.fullGraph N) (hcov : matchedFinset N = univ)
    (hi : Set.InjOn G.paid (P : Set E))
    (hsel : P.image G.paid = lost N (G.cyclePart N x))

include hn hcov hi hsel in
omit [DecidableEq F] in
private theorem cyclePaid_covers : Covers G.paid P (G.cyclePart N x) := by
  have hp {d : E} (hd : d ∈ P) : G.paid d ∈ lost N (G.cyclePart N x) := by
    rw [← hsel]
    exact mem_image_of_mem _ hd
  constructor
  · intro d hd v hv
    obtain ⟨hd,u,hu,hu'⟩ := mem_filter.mp (hp hd)
    exact cycle_matched_closed hu hd hu' hv
  · intro v hv
    obtain ⟨_,a,ha,hva⟩ := mem_filter.mp (show v ∈ matchedFinset N from hcov ▸ mem_univ v)
    have hmem : a ∈ lost N (G.cyclePart N x) := mem_filter.mpr ⟨ha,v,hv,hva⟩
    rw [← hsel] at hmem
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hmem
    refine ⟨d,⟨hd,hva⟩,?_⟩
    rintro f ⟨hf,hvf⟩
    exact hi hf hd (cycle_matched_unique hn (mem_filter.mp (hp hf)).1 ha hvf hva)

variable [DecidableEq E]

private theorem cycle_side {L : Type} [Fintype L] [DecidableEq L]
    {ends : L → Sym2 V} {D : Finset L} {T : Finset V} {d : L}
    (hc : (edgeCut ends T ∩ D).card = 0) (hd : d ∈ D)
    (he : ends d = s(u,v)) : u ∈ T ↔ v ∈ T := by
  have hn : d ∉ edgeCut ends T := fun h =>
    notMem_empty d ((card_eq_zero.mp hc) ▸ mem_inter.mpr ⟨h,hd⟩)
  rw [mem_cut_of_eq he] at hn
  exact ⟨fun hu => Classical.byContradiction fun hv => hn (.inl ⟨hu,hv⟩),
    fun hv => Classical.byContradiction fun hu => hn (.inr ⟨hv,hu⟩)⟩

include hfull hn hcov hi hsel in
/-- Any choice of one label per matching edge in the selected component
activates all its blocks for exactly one link per block, with no repair. -/
theorem cycle_labels_spec :
    G.GoodOn hm ((G.cyclePart N x).image (G.blockOf hm)) P ∅ ∧
    P.card = ((G.cyclePart N x).image (G.blockOf hm)).card := by
  have hf := cycleFree_covers (N := N) (x := x) hm hfull
  have hp := cyclePaid_covers hn hcov hi hsel
  constructor
  · intro T hcut _ u v hu hv
    have hc := hf.count G.free_loopless T
    have hd := hp.count G.paid_loopless T
    have hle : (edgeCut G.free T ∩ G.cycleFree (G.cyclePart N x)).card ≤
        (edgeCut G.free T).card := card_le_card inter_subset_left
    have h0 : (edgeCut G.free T ∩ G.cycleFree (G.cyclePart N x)).card = 0 := by omega
    have h1 : (edgeCut G.paid T ∩ P).card = 0 := by omega
    apply cyclePart_constant (G := G) (N := N) (x := x) (fun v => v ∈ T) _
      ((block_mem_cycle_image hm).mp hu) ((block_mem_cycle_image hm).mp hv)
    intro a ha b hab
    rcases hab.2 with ⟨f,he⟩ | he
    · exact cycle_side h0 (mem_filter.mpr ⟨mem_univ _,a,ha,by rw [he]; simp⟩) he
    · have hmem : s(a,b) ∈ lost N (G.cyclePart N x) :=
        mem_filter.mpr ⟨he,a,ha,Sym2.mem_mk_left ..⟩
      rw [← hsel] at hmem
      obtain ⟨d,hde,hed⟩ := mem_image.mp hmem
      exact cycle_side h1 hde hed
  · rw [← cycleFree_image hm hfull,card_image_of_injective _ Sum.inl_injective]
    have h1 := hf.card G.free_loopless
    have h2 := hp.card G.paid_loopless
    omega

variable (he : G.paid e = s(x,y)) (hne : G.blockOf hm x ≠ G.blockOf hm y)
    (hedge : G.paid e ∈ N)

include hn he hne hedge in
omit [DecidableEq F] in
/-- Parallel links realizing the specified edge can be resolved in favor
of the label selected by the two perfect matching tests. -/
theorem first_cycle_labels :
    ∃ P : Finset E, e ∈ P ∧ Set.InjOn G.paid (P : Set E) ∧
      P.image G.paid = lost N (G.cyclePart N x) := by
  let D := lost N (G.cyclePart N x)
  have pick (a : ↥D) : ∃ d, G.paid d = a.val ∧ (a.val = G.paid e → d = e) := by
    by_cases h : a.val = G.paid e
    · exact ⟨e,h.symm,fun _ => rfl⟩
    obtain ⟨d,hd⟩ := cycle_paid_exists hm hn he hne hedge a.property
    exact ⟨d,hd,fun h' => (h h').elim⟩
  choose select hs using pick
  have hx : x ∈ G.cyclePart N x := (G.mem_cyclePart N).mpr .rfl
  have hmem : G.paid e ∈ D := mem_filter.mpr ⟨hedge,x,hx,by rw [he]; simp⟩
  refine ⟨univ.image select,mem_image.mpr ⟨⟨_,hmem⟩,mem_univ _,(hs _).2 rfl⟩,?_,?_⟩
  · intro d hd f hf hdf
    obtain ⟨a,_,rfl⟩ := mem_image.mp hd
    obtain ⟨b,_,rfl⟩ := mem_image.mp hf
    exact congrArg select (Subtype.ext ((hs a).1.symm.trans (hdf.trans (hs b).1)))
  · rw [image_image]
    ext a
    simp only [mem_image,mem_univ,true_and,Function.comp_apply,(hs _).1]
    exact ⟨fun ⟨b,hb⟩ => hb ▸ b.property,fun ha => ⟨⟨a,ha⟩,rfl⟩⟩

include hfull hn hcov he hne hedge in
/-- The first alternating cycle activates both ends of the specified link
and protects the actual free edge of the root. -/
theorem first_cycle :
    ∃ (A : Finset G.Block) (P : Finset E),
      G.blockOf hm x ∈ A ∧ G.blockOf hm y ∈ A ∧ e ∈ P ∧
      G.GoodOn hm A P ∅ ∧ P.card = A.card := by
  obtain ⟨P,hp,hi,hsel⟩ := first_cycle_labels hm hn he hne hedge
  have hx : x ∈ G.cyclePart N x := (G.mem_cyclePart N).mpr .rfl
  have hy : y ∈ G.cyclePart N x :=
    cycle_matched_closed hx hedge (by rw [he]; simp) (by rw [he]; simp)
  exact ⟨_,P,mem_image_of_mem _ hx,mem_image_of_mem _ hy,hp,
    cycle_labels_spec hm hfull hn hcov hi hsel⟩

include hm in
omit [DecidableEq E] [DecidableEq F] in
/-- The free matching remains a matching in the full simple graph. -/
theorem fullGraph_free_matching : IsEdgeMatching G.fullGraph (univ.image G.free) := by
  constructor
  · intro a ha
    obtain ⟨f,_,rfl⟩ := mem_image.mp ha
    obtain ⟨u,v,hf⟩ : ∃ u v, G.free f = s(u,v) := by
      obtain ⟨u,v⟩ := G.free f
      exact ⟨u,v,rfl⟩
    rw [hf]
    exact G.fullGraph.mem_edgeFinset.mpr (G.fullGraph_adj_iff.mpr (.inl ⟨f,hf⟩))
  · intro a ha b hb hne v
    obtain ⟨f,_,rfl⟩ := mem_image.mp ha
    obtain ⟨g,_,rfl⟩ := mem_image.mp hb
    exact fun h => hne (congrArg G.free (G.free_unique hm h.1 h.2))

include hm hfull in
omit [DecidableEq E] [DecidableEq F] in
/-- A perfect free matching certifies the full graph matching test. -/
theorem fullGraph_matchable : Matchable G.fullGraph univ := by
  refine ⟨_,fullGraph_free_matching hm,eq_univ_of_forall ?_⟩
  intro v
  obtain ⟨f,hf⟩ := hfull v
  exact mem_filter.mpr ⟨mem_univ _,G.free f,mem_image_of_mem _ (mem_univ _),hf⟩

end MAP.Network
