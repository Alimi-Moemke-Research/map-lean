/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.RootAssignment
public import MAP.GallaiConnected
public import MAP.Separator
public import MAP.Prescribe
public import MAP.Deletion

/-!
# Exposing the charged vertices by one flexibility operation

In Section 6, let W be the union of F and all components confined to F.
A matching missing z outside W can be kept there. Inside W the assignment
avoiding the component of u leaves exactly u and a chosen vertex of F
uncovered. Joining u to z now leaves only the chosen vertex uncovered.
-/

@[expose] public section
namespace MAP.Matching

open Finset MAP.Separator
open Cslib.Combinatorics.HamiltonianAndGallai

variable {V : Type*} [Fintype V] [DecidableEq V]
    {G G' : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    {M : Finset (Sym2 V)} {F W U : Finset V} {D : Finset (Finset V)} {r a u z : V}

omit [DecidableEq V] in
theorem edge_matching_mono (h : G ≤ G') (hM : IsEdgeMatching G M) :
    IsEdgeMatching G' M := by
  refine ⟨?_,hM.2⟩
  rintro ⟨v,w⟩ hvw
  exact G'.mem_edgeFinset.mpr (h (G.mem_edgeFinset.mp (hM.1 hvw)))

/-- A near-perfect matching missing z covers exactly the complement of z. -/
theorem covered_erase (hM : IsEdgeMatching G M)
    (hone : 2 * M.card + 1 = Fintype.card V) (hz : z ∉ matchedFinset M) :
    matchedFinset M = univ.erase z := by
  apply eq_of_subset_of_card_le
  · intro x hx
    exact mem_erase.mpr ⟨fun h => hz (h ▸ hx),mem_univ _⟩
  · rw [matchedFinset_card_eq_two_mul hM,card_erase_of_mem (mem_univ z),card_univ]
    omega

/-- Adding edges preserves exposability if a near-perfect matching exists. -/
theorem gallaiD_mono_near (h : G ≤ G') (hM : IsEdgeMatching G M)
    (hone : 2 * M.card + 1 = Fintype.card V) : gallaiD G ⊆ gallaiD G' := by
  intro v hv
  obtain ⟨P,hP,hvP⟩ := (mem_gallaiD_iff G v).mp hv
  have he : 2 * P.card + 1 = Fintype.card V := by
    rw [hP.2,← (near_perfect_edge_max hM hone).2]
    exact hone
  exact (mem_gallaiD_iff G' v).mpr
    ⟨P,near_perfect_edge_max (edge_matching_mono h hP.1) he,hvP⟩

/-- On the complement of a set closed under matching edges, retain
precisely the old matching coverage outside that set. -/
theorem restrict_complement (hM : IsEdgeMatching G M)
    (hclosed : ∀ x ∈ W, ∀ y, s(x,y) ∈ M → y ∈ W) :
    ∃ P, IsEdgeMatching G P ∧ matchedFinset P = matchedFinset M \ W := by
  let P := M.filter fun e => ∀ x ∈ e, x ∉ W
  refine ⟨P,edgeMatching_subset hM (filter_subset _ _),?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨_,e,he,hxe⟩ := mem_filter.mp hx
    obtain ⟨hem,hout⟩ := mem_filter.mp he
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,e,hem,hxe⟩,hout x hxe⟩
  · intro hx
    obtain ⟨hxM,hxW⟩ := mem_sdiff.mp hx
    obtain ⟨_,e,he,hxe⟩ := mem_filter.mp hxM
    obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp hxe
    refine mem_filter.mpr ⟨mem_univ _,s(x,y),mem_filter.mpr ⟨he,?_⟩,Sym2.mem_mk_left ..⟩
    intro w hw
    rcases Sym2.mem_iff.mp hw with rfl | rfl
    · exact hxW
    · exact fun hy => hxW (hclosed _ hy _ (by rwa [Sym2.eq_swap]))

/-- The subfamily confined to F has no exits except to F. -/
theorem confined_exits :
    ∀ L ∈ confined D (neighborhood G) F, ∀ v ∈ L, ∀ w, G.Adj v w → w ∉ L → w ∈ F :=
  fun _ hL v hv _ hvw hw => (mem_filter.mp hL).2
    (mem_neighborhood.mpr ⟨hw,v,hv,hvw.symm⟩)

/-- Use the strengthened Hall inequality to reserve both a and u
inside the union of F and its confined components. -/
theorem expose_inside
    (hD : D ⊆ inducedCompFinsets G (gallaiD G))
    (hF : F ⊆ gallaiA G) (hmin : Minimal D (neighborhood G) F)
    (heq : (confined D (neighborhood G) F).card = F.card)
    (hU : U ∈ confined D (neighborhood G) F) (hu : u ∈ U) (ha : a ∈ F) :
    ∃ P, IsEdgeMatching G P ∧ matchedFinset P =
      (F ∪ (confined D (neighborhood G) F).biUnion id) \ {a,u} := by
  let H := confined D (neighborhood G) F
  change U ∈ H at hU
  change H.card = F.card at heq
  change ∃ P, IsEdgeMatching G P ∧ matchedFinset P = (F ∪ H.biUnion id) \ {a,u}
  have hh : H ⊆ inducedCompFinsets G (gallaiD G) := (filter_subset _ _).trans hD
  have hsub : H.erase U ⊆ inducedCompFinsets G (gallaiD G) := (erase_subset _ _).trans hh
  have hp := MAP.Gallai.pairwise_components G (gallaiD G)
  have hp' : (↑(H.erase U) : Set (Finset V)).PairwiseDisjoint id :=
    fun _ h _ h' hne => hp (hsub h) (hsub h') hne
  have hd : Disjoint F (H.biUnion id) := by
    apply disjoint_left.mpr
    intro v hv hw
    obtain ⟨L,hL,hvL⟩ := mem_biUnion.mp hw
    exact disjoint_left.mp (gallai_partition_props G).disjoint_DA
      ((mem_inducedCompFinsets_props G _ (hh hL)).subset hvL) (hF hv)
  have hdis : Disjoint U ((H.erase U).biUnion id) := by
    apply disjoint_left.mpr
    intro v hv hw
    obtain ⟨L,hL,hvL⟩ := mem_biUnion.mp hw
    exact disjoint_left.mp (hp (hh hU) (hsub hL) (Ne.symm (mem_erase.mp hL).1)) hv hvL
  have hparts : H.biUnion id = U ∪ (H.erase U).biUnion id := by
    conv => lhs; rw [← insert_erase hU,biUnion_insert,id_eq]
  rw [hparts] at hd
  obtain ⟨hfu,hfd⟩ := disjoint_union_right.mp hd
  have he : (F.erase a).card = (H.erase U).card := by
    rw [card_erase_of_mem ha,card_erase_of_mem hU,heq]
  obtain ⟨f,hi,hf⟩ := hmin.assign_avoiding ha U
  let g : ↥(F.erase a) → ↥(H.erase U) := fun b =>
    ⟨f b,mem_erase.mpr ⟨(hf b).2.2,(hf b).1⟩⟩
  have hg (b : ↥(F.erase a)) : ∃ v ∈ (g b).val, G.Adj b.val v :=
    (mem_neighborhood.mp (hf b).2.1).2
  choose x hx ha' using hg
  obtain ⟨P,hP,_,hcover⟩ := assemble_perfect hp'
    (hfu.mono (erase_subset a F) (erase_subset u U)) (hfd.mono_left (erase_subset _ _))
    (hdis.mono_left (erase_subset _ _))
    (fun L hL => (mem_inducedCompFinsets_props G _ (hsub hL)).nonempty)
    (fun L hL _ hv => MAP.Gallai.delete_in_component G (hsub hL) hv)
    (MAP.Gallai.delete_in_component G (hh hU) hu) he g
    (fun _ _ h => hi (congrArg Subtype.val h)) x hx ha'
  refine ⟨P,hP,?_⟩
  rw [hcover,hparts]
  have hnu := disjoint_left.mp hfu ha
  have hna := disjoint_left.mp hfd ha
  have hnf := disjoint_right.mp hfu hu
  have hnd := disjoint_left.mp hdis hu
  clear * - hnu hna hnf hnd
  ext v
  simp only [mem_union,mem_erase,mem_sdiff,mem_insert,mem_singleton]
  grind

/-- The extra edge fills the two holes u and z and leaves exactly a
uncovered. -/
theorem join_exposure {P Q : Finset (Sym2 V)}
    (hP : IsEdgeMatching G P) (hQ : IsEdgeMatching G Q)
    (hpin : matchedFinset P = W \ {a,u})
    (hqout : matchedFinset Q = univ.erase z \ W)
    (ha : a ∈ W) (hu : u ∈ W) (hz : z ∉ W) (hne : a ≠ u)
    (h : G ≤ G') (hedge : G'.Adj u z) : a ∈ gallaiD G' := by
  have hd : Disjoint (matchedFinset P) (matchedFinset Q) := by
    rw [hpin,hqout]
    exact disjoint_left.mpr fun _ hp hq => (mem_sdiff.mp hq).2 (mem_sdiff.mp hp).1
  have hm := edge_matching_mono h (matching_union hP hQ hd)
  have hc : matchedFinset (P ∪ Q) = univ \ {a,u,z} := by
    rw [covered_union,hpin,hqout]
    clear * - ha hu hz
    ext v
    simp only [mem_sdiff,mem_union,mem_insert,mem_univ,mem_singleton,mem_erase]
    grind
  have huz := add_prescribed hedge hm (by rw [hc]; simp) (by rw [hc]; simp)
  have hcov : matchedFinset (insert s(u,z) (P ∪ Q)) = univ.erase a := by
    have hs : matchedFinset ({s(u,z)} : Finset (Sym2 V)) = {u,z} := by
      ext v
      simp [matchedFinset,Sym2.mem_iff]
    rw [← singleton_union,covered_union,hs,hc]
    clear * - ha hu hz hne
    ext v
    simp only [mem_sdiff,mem_union,mem_insert,mem_univ,mem_singleton,mem_erase]
    grind
  have hnear := card_erase_add_one (mem_univ a)
  rw [← hcov, matchedFinset_card_eq_two_mul huz.1, card_univ] at hnear
  exact (mem_gallaiD_iff G' a).mpr ⟨_,near_perfect_edge_max huz.1 hnear,
    by rw [hcov]; exact notMem_erase _ _⟩

/-- Section 6, the matching step for a fixed choice u,z. The old
matching missing z is retained off W. The only required new edge is uz.
The same new graph works for every vertex of F. -/
theorem expose_confined (hM : IsEdgeMatching G M)
    (hone : 2 * M.card + 1 = Fintype.card V)
    (hD : D ⊆ inducedCompFinsets G (gallaiD G))
    (hF : F ⊆ gallaiA G) (hmin : Minimal D (neighborhood G) F)
    (hU : U ∈ confined D (neighborhood G) F) (hu : u ∈ U)
    (hz : z ∈ gallaiD G) (hzout : z ∉ (confined D (neighborhood G) F).biUnion id)
    (h : G ≤ G') (hedge : G'.Adj u z) : F ⊆ gallaiD G' := by
  let H := confined D (neighborhood G) F
  let W := F ∪ H.biUnion id
  have hh : H ⊆ inducedCompFinsets G (gallaiD G) := (filter_subset _ _).trans hD
  have havoid (L : Finset V) (hL : L ∈ H) : z ∉ L :=
    fun hzl => hzout (mem_biUnion.mpr ⟨L,hL,hzl⟩)
  have hd := (gallai_partition_props G).disjoint_DA
  have hzW : z ∉ W := by
    intro hz'
    exact (mem_union.mp hz').elim (fun hzf => disjoint_left.mp hd hz (hF hzf)) hzout
  have huW : u ∈ W := mem_union_right _ (mem_biUnion.mpr ⟨U,hU,hu⟩)
  obtain ⟨N,hN,hzn⟩ := (mem_gallaiD_iff G z).mp hz
  have hone' : 2 * N.card + 1 = Fintype.card V := by
    rw [hN.2,← (near_perfect_edge_max hM hone).2]
    exact hone
  obtain ⟨heq,_,hclosed⟩ := gallai_confined_assignment hN.1 hone' hzn hh havoid
    hmin.large confined_exits
  obtain ⟨Q,hQ,hout⟩ := restrict_complement hN.1 hclosed
  rw [covered_erase hN.1 hone' hzn] at hout
  intro a ha
  have hne : a ≠ u := fun h' => disjoint_left.mp hd
    ((mem_inducedCompFinsets_props G _ (hh hU)).subset hu) (h' ▸ hF ha)
  obtain ⟨P,hP,hpin⟩ := expose_inside hD hF hmin heq hU hu ha
  exact join_exposure hP hQ hpin hout (mem_union_left _ ha) huW hzW hne h hedge

/-- The choice in Lemma 4.2. There is a free pair bu with b in F
and a neighbor z of b such that adding uz exposes all of F. The
missing adjacency uz certifies that bu was not flexible already.
The vertex witness z is exposable and lies outside all confined
components. -/
theorem choose_exposure (hM : IsEdgeMatching G M)
    (hone : 2 * M.card + 1 = Fintype.card V) (hm : r ∉ matchedFinset M)
    (hD : D ⊆ inducedCompFinsets G (gallaiD G))
    (havoid : ∀ L ∈ D, r ∉ L)
    (hF : F ⊆ gallaiA G) (hmin : Minimal D (neighborhood G) F) :
    ∃ b ∈ F, ∃ u z, s(b,u) ∈ M ∧ G.Adj b z ∧ ¬ G.Adj u z ∧
      z ∈ gallaiD G ∧ z ∉ (confined D (neighborhood G) F).biUnion id ∧
      ∀ (J : SimpleGraph V) [DecidableRel J.Adj], G ≤ J → J.Adj u z → F ⊆ gallaiD J := by
  let H := confined D (neighborhood G) F
  have hh : H ⊆ inducedCompFinsets G (gallaiD G) := (filter_subset _ _).trans hD
  have havoid' (L : Finset V) (hL : L ∈ H) : r ∉ L :=
    havoid L (mem_filter.mp hL).1
  obtain ⟨heq,⟨f,hf⟩,_⟩ := gallai_confined_assignment hM hone hm hh havoid'
    hmin.large confined_exits
  have hne : H.Nonempty := card_pos.mp (heq.symm ▸ card_pos.mpr hmin.nonempty)
  obtain ⟨b,hb,L,hL,hout,z,hz,hbz⟩ := gallai_outside_neighbor hM hone hF hh hne heq.le
  obtain ⟨u,hu,hbu⟩ := hf ⟨b,hb⟩
  have hzD := (mem_inducedCompFinsets_props G _ hL).subset hz
  have hzout : z ∉ H.biUnion id := by
    intro hz'
    obtain ⟨K,hK,hzK⟩ := mem_biUnion.mp hz'
    have hne' : L ≠ K := fun h => hout (h ▸ hK)
    exact disjoint_left.mp (MAP.Gallai.pairwise_components G _ hL (hh hK) hne') hz hzK
  have hU := (f ⟨b,hb⟩).property
  have hnot : ¬ G.Adj u z := by
    intro h
    exact hzout (mem_biUnion.mpr ⟨_,hU,
      (mem_inducedCompFinsets_props G _ (hh hU)).closed u hu z hzD h⟩)
  refine ⟨b,hb,u,z,hbu,hbz,hnot,hzD,hzout,?_⟩
  intro J _ h hnew
  exact expose_confined hM hone hD hF hmin hU hu hzD hzout h hnew

/-- If the endpoint graph still fails to be factor-critical, the
family of components away from the root has the required size and
admits a minimal qualifying set for the preceding construction. -/
theorem exists_charge_set (conn : G.Connected) (hn : ¬ IsFactorCritical G)
    (hM : IsEdgeMatching G M) (hone : 2 * M.card + 1 = Fintype.card V)
    (hm : r ∉ matchedFinset M) :
    ∃ (D : Finset (Finset V)) (F : Finset V), D ⊆ inducedCompFinsets G (gallaiD G) ∧
      (∀ L ∈ D, r ∉ L) ∧ F ⊆ gallaiA G ∧ Minimal D (neighborhood G) F ∧
      D.card = (gallaiA G).card ∧ (∀ L ∈ D, (neighborhood G L).Nonempty) := by
  have hr := (mem_gallaiD_iff G r).mpr ⟨M,near_perfect_edge_max hM hone,hm⟩
  let R := iterInducedNbh G (gallaiD G) (gallaiD G).card {r}
  have hR : R ∈ inducedCompFinsets G (gallaiD G) := mem_image.mpr ⟨r,hr,rfl⟩
  have hrR : r ∈ R := subset_iterInducedNbh G _ _ _ (mem_singleton_self _)
  let D := (inducedCompFinsets G (gallaiD G)).erase R
  have hsub : D ⊆ inducedCompFinsets G (gallaiD G) := erase_subset _ _
  have havoid (L : Finset V) (hL : L ∈ D) : r ∉ L :=
    disjoint_left.mp (MAP.Gallai.pairwise_components G _ hR (hsub hL)
      (Ne.symm (mem_erase.mp hL).1)) hrR
  obtain ⟨f,_⟩ := gallai_root_assignment hM hone hR hrR hm
  have hcard : D.card = (gallaiA G).card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr f.symm
  have hN (L : Finset V) (hL : L ∈ D) : neighborhood G L ⊆ gallaiA G := by
    intro x hx
    obtain ⟨hx',v,hv,hxv⟩ := mem_neighborhood.mp hx
    exact MAP.Gallai.exits G (hsub hL) hv hx' hxv.symm
  obtain ⟨F,hF,hmin⟩ := exists_minimal (MAP.Gallai.separator_nonempty G conn hn hM hone)
    hcard.ge hN
  refine ⟨D,F,hsub,havoid,hF,hmin,hcard,?_⟩
  intro L hL
  by_contra ht
  have hne := (mem_inducedCompFinsets_props G _ (hsub hL)).nonempty
  have heq := MAP.Gallai.eq_univ_of_closed G conn hne (by
    intro x hx y hadj
    by_contra hy
    exact ht ⟨y,mem_neighborhood.mpr ⟨hy,x,hx,hadj.symm⟩⟩)
  exact havoid L hL (by rw [heq]; exact mem_univ _)

end MAP.Matching
