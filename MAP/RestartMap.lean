/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.ContractEndpoint
public import MAP.EndpointCharge

/-!
# Transport inside a region when changing the root

The old root is outside the region. All other endpoints retain their
block identifiers until their block becomes the new root. Thus a pair
of one block can be collapsed while preserving any matching inside
the region that omits one of its endpoints.
-/

@[expose] public section
namespace MAP.Matching

open Finset
open Cslib.Combinatorics.HamiltonianAndGallai

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {J : SimpleGraph V} [DecidableRel J.Adj] {K : SimpleGraph W} [DecidableRel K.Adj]

/-- A map that preserves adjacency and is injective on the covered
vertices sends a matching to a matching covering their image. -/
theorem matching_on_image {M : Finset (Sym2 V)} (hm : IsEdgeMatching J M)
    (f : V → W) (hinj : Set.InjOn f (↑(matchedFinset M) : Set V))
    (hadj : ∀ a ∈ matchedFinset M, ∀ b ∈ matchedFinset M, J.Adj a b → K.Adj (f a) (f b)) :
    ∃ P, IsEdgeMatching K P ∧ matchedFinset P = (matchedFinset M).image f := by
  have cov {e : Sym2 V} {a : V} (he : e ∈ M) (ha : a ∈ e) : a ∈ matchedFinset M :=
    mem_filter.mpr ⟨mem_univ _,e,he,ha⟩
  refine ⟨M.image (Sym2.map f),⟨?_,?_⟩,?_⟩
  · intro e he
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp he
    exact K.mem_edgeFinset.mpr (hadj a (cov hab (Sym2.mem_mk_left ..))
      b (cov hab (Sym2.mem_mk_right ..)) (J.mem_edgeFinset.mp (hm.1 hab)))
  · intro e he g hg hne v hv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hg
    obtain ⟨x,hx,rfl⟩ := Sym2.mem_map.mp hv.1
    obtain ⟨y,hy,hyx⟩ := Sym2.mem_map.mp hv.2
    have h : y = x := hinj (cov hb hy) (cov ha hx) hyx
    exact hm.2 a ha b hb (fun he => hne (congrArg _ he)) x ⟨hx,h ▸ hy⟩
  · ext v
    constructor
    · intro hv
      obtain ⟨_,e,he,hve⟩ := mem_filter.mp hv
      obtain ⟨e,he',rfl⟩ := mem_image.mp he
      obtain ⟨x,hx,rfl⟩ := Sym2.mem_map.mp hve
      exact mem_image.mpr ⟨x,cov he' hx,rfl⟩
    · intro hv
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
      obtain ⟨_,e,he,hxe⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_univ _,_,mem_image_of_mem _ he,
        Sym2.mem_map.mpr ⟨x,hxe,rfl⟩⟩

end MAP.Matching

namespace MAP.Endpoint

open Finset MAP.Matching MAP.Flexibility
open Cslib.Combinatorics.HamiltonianAndGallai

variable {V F E : Type} (G : Network V F E) (A R : Finset G.Block)
    [DecidableEq V] [DecidableEq F]

variable [Fintype F] (hm : G.FreeMatching) (o : Orientation G)

/-- Away from the old root, projection commutes with changing roots. -/
theorem restart_project {v : V} (hv : project G A hm o v ≠ none) :
    collapse G A R (project G A hm o v) = project G R hm o v := by
  have hn : G.blockOf hm v ∉ A := fun h => hv ((project_none G A hm o).mpr h)
  simp [project,hn,collapse]

private theorem restart_admits {x : V} {p : Point G A} (hp : p ≠ none)
    (h : Admits G A hm o ∅ x p) : Admits G R hm o ∅ x (collapse G A R p) := by
  have hn : project G A hm o x ≠ none := by
    intro he
    exact hp ((tag_none G A).mp (h.1.trans ((tag_none G A).mpr he)))
  rw [Admits,← restart_project G A R hm o hn,tag_collapse,tag_collapse]
  exact ⟨congrArg (collapseTag G R) h.1,
    h.2.imp (congrArg (collapse G A R)) (flexible_collapseTag G R ∅)⟩

theorem restart_adj {p q : Point G A} (hp : p ≠ none) (hq : q ≠ none)
    (h : (graph G A hm o ∅).Adj p q) (hne : collapse G A R p ≠ collapse G A R q) :
    (graph G R hm o ∅).Adj (collapse G A R p) (collapse G A R q) := by
  refine ⟨hne,?_⟩
  by_cases ht : tag G R (collapse G A R p) = tag G R (collapse G A R q)
  · exact .inl ht
  have htag : tag G A p ≠ tag G A q := fun he => ht (by rw [tag_collapse,tag_collapse,he])
  obtain ⟨e,_,x,y,he,hx,hy⟩ := h.2.resolve_left htag
  exact .inr ⟨e,ht,x,y,he,restart_admits G A R hm o hp hx,restart_admits G A R hm o hq hy⟩

variable [Fintype V] {b u a : Point G A} {r : G.Block} {W : Finset (Point G A)}

omit [Fintype F] [Fintype V] in
theorem restart_root (htag : tag G A b = some r) : collapse G A {r} b = none := by
  apply (tag_none G _).mp
  rw [tag_collapse,htag]
  simp [collapseTag]

private theorem restart_pair {p : Point G A} (hpair : s(b,u) ∈ matching G A)
    (htag : tag G A b = some r) (hp : p ≠ none) (hc : collapse G A {r} p = none) :
    p = b ∨ p = u := by
  have he : tag G A p = tag G A b := by
    rw [htag]
    rcases p with _ | ⟨d,t⟩
    · exact (hp rfl).elim
    by_cases h : d.val = r
    · simp [tag,h]
    · simp [collapse,h] at hc
  obtain ⟨d,_,heq⟩ := mem_image.mp hpair
  rcases p with _ | ⟨c,t⟩
  · exact (hp rfl).elim
  rcases Sym2.eq_iff.mp heq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals
    have hc' : c = d := Subtype.ext (Option.some.inj he)
    subst c
    cases t <;> simp

/-- Only the two endpoints of the new root can coincide under projection
inside a region avoiding the old root. -/
theorem restart_inj (hpair : s(b,u) ∈ matching G A) (htag : tag G A b = some r)
    (hout : none ∉ W) :
    Set.InjOn (collapse G A {r}) (↑(W.erase u) : Set (Point G A)) := by
  intro p hp q hq he
  obtain ⟨hpu,hpW⟩ := mem_erase.mp hp
  obtain ⟨hqu,hqW⟩ := mem_erase.mp hq
  by_cases hn : collapse G A {r} p = none
  · have hb := (restart_pair G A hpair htag (fun h => hout (h ▸ hpW)) hn).resolve_right hpu
    have hc := (restart_pair G A hpair htag (fun h => hout (h ▸ hqW))
      (he.symm.trans hn)).resolve_right hqu
    exact hb.trans hc.symm
  exact collapse_inj G A {r} p q hn he

/-- A union of matching pairs remains closed under the matching after
changing the root. The previous root is absent from the source region. -/
theorem restart_closed (hout : none ∉ W)
    (hclosed : ∀ x ∈ W, ∀ y, s(x,y) ∈ matching G A → y ∈ W) :
    ∀ x ∈ W.image (collapse G A R), ∀ y, s(x,y) ∈ matching G R →
      y ∈ W.image (collapse G A R) := by
  intro x hx y hxy
  have hn : x ≠ none := by
    rintro rfl
    exact matching_misses_root G R
      (mem_filter.mpr ⟨mem_univ _,_,hxy,Sym2.mem_mk_left ..⟩)
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  have ht := (surviving_tag G A R hn).symm.trans (matching_tag G R hxy)
  rcases p with _ | ⟨c,t⟩
  · exact (hout hp).elim
  rcases y with _ | ⟨d,v⟩
  · cases ht
  have he : c.val = d.val := Option.some.inj ht
  refine mem_image.mpr ⟨some (c,v),?_,?_⟩
  · by_cases hv : t = v
    · exact hv ▸ hp
    apply hclosed _ hp
    cases t <;> cases v
    · exact (hv rfl).elim
    · exact pair_mem G A c
    · rw [Sym2.eq_swap]
      exact pair_mem G A c
    · exact (hv rfl).elim
  · simp [collapse,he,d.property]

variable [Fintype E]

/-- A matching of W missing a and u induces one of the projected
region missing the image of a. Here b takes the place of the new root. -/
private theorem restart_inside (hpair : s(b,u) ∈ matching G A) (htag : tag G A b = some r)
    (hout : none ∉ W) (hb : b ∈ W) (haW : a ∈ W) (hau : a ≠ u)
    {P : Finset (Sym2 (Point G A))} (hp : IsEdgeMatching (graph G A hm o ∅) P)
    (hcov : matchedFinset P = W \ {a,u}) :
    ∃ Q, IsEdgeMatching (graph G {r} hm o ∅) Q ∧
      matchedFinset Q = (W.image (collapse G A {r})).erase (collapse G A {r} a) := by
  let f := collapse G A {r}
  have hi := restart_inj G A hpair htag hout
  have hsub : matchedFinset P ⊆ W.erase u := by
    rw [hcov]
    intro x hx
    obtain ⟨hxW,hx⟩ := mem_sdiff.mp hx
    exact mem_erase.mpr ⟨fun h => hx (by simp [h]),hxW⟩
  have hn {x} (hx : x ∈ matchedFinset P) : x ≠ none :=
    fun h => hout (h ▸ (mem_erase.mp (hsub hx)).2)
  have hadj {x y} (hx : x ∈ matchedFinset P) (hy : y ∈ matchedFinset P)
      (h : (graph G A hm o ∅).Adj x y) : (graph G {r} hm o ∅).Adj (f x) (f y) :=
    restart_adj G A {r} hm o (hn hx) (hn hy) h
      (fun he => h.ne (hi (hsub hx) (hsub hy) he))
  obtain ⟨Q,hQ,hc⟩ := matching_on_image hp f
    (fun _ hx _ hy => hi (hsub hx) (hsub hy)) (fun _ hx _ hy => hadj hx hy)
  refine ⟨Q,hQ,?_⟩
  rw [hc,hcov]
  have hadj' : (graph G A hm o ∅).Adj b u :=
    (graph G A hm o ∅).mem_edgeFinset.mp ((matching_ok G A hm o ∅).1 hpair)
  have hbu := hadj'.ne
  have hfu : f b = f u := by
    have hr := restart_root G A htag
    exact hr.trans (collapse_matching G A {r} b u hpair hr).symm
  ext v
  constructor
  · intro hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    obtain ⟨hxW,hx⟩ := mem_sdiff.mp hx
    have hxu : x ≠ u := fun h => hx (by simp [h])
    refine mem_erase.mpr ⟨?_,mem_image_of_mem _ hxW⟩
    intro he
    have hxa := hi (mem_erase.mpr ⟨hxu,hxW⟩) (mem_erase.mpr ⟨hau,haW⟩) he
    exact hx (by simp [hxa])
  · intro hv
    obtain ⟨hv,hvm⟩ := mem_erase.mp hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hvm
    by_cases hxu : x = u
    · subst x
      have hba : b ≠ a := fun h => hv (hfu.symm.trans (congrArg f h))
      exact mem_image.mpr ⟨b,mem_sdiff.mpr ⟨hb,by simp [hba,hbu]⟩,hfu⟩
    have hxa : x ≠ a := fun h => hv (congrArg f h)
    exact mem_image.mpr ⟨x,mem_sdiff.mpr ⟨hx,by simp [hxa,hxu]⟩,rfl⟩

/-- Reinsert the fixed pair matching outside the projected region.
The resulting matching exposes exactly the chosen vertex. -/
theorem restart_exposed (hpair : s(b,u) ∈ matching G A) (htag : tag G A b = some r)
    (hout : none ∉ W) (hclosed : ∀ x ∈ W, ∀ y, s(x,y) ∈ matching G A → y ∈ W)
    (hb : b ∈ W) (ha : a ∈ W) (hau : a ≠ u)
    {P : Finset (Sym2 (Point G A))} (hp : IsEdgeMatching (graph G A hm o ∅) P)
    (hcov : matchedFinset P = W \ {a,u}) :
    collapse G A {r} a ∈ gallaiD (graph G {r} hm o ∅) := by
  obtain ⟨Q,hQ,hqin⟩ := restart_inside G A hm o hpair htag hout hb ha hau hp hcov
  obtain ⟨T,hT,htout⟩ := restrict_complement (matching_ok G {r} hm o ∅)
    (restart_closed G A {r} hout hclosed)
  rw [matching_coverage] at htout
  have hd : Disjoint (matchedFinset Q) (matchedFinset T) := by
    rw [hqin,htout]
    exact disjoint_left.mpr fun _ hq ht => (mem_sdiff.mp ht).2 (mem_erase.mp hq).2
  have hm' := matching_union hQ hT hd
  have hall : matchedFinset (Q ∪ T) = univ.erase (collapse G A {r} a) := by
    rw [covered_union,hqin,htout]
    have hn : none ∈ W.image (collapse G A {r}) :=
      mem_image.mpr ⟨b,hb,restart_root G A htag⟩
    have hfa : collapse G A {r} a ∈ W.image (collapse G A {r}) := mem_image_of_mem _ ha
    clear * - hn hfa
    ext x
    simp only [mem_union,mem_erase,mem_sdiff,mem_univ]
    grind
  have hnear := card_erase_add_one (mem_univ (collapse G A {r} a))
  rw [← hall,matchedFinset_card_eq_two_mul hm',card_univ] at hnear
  exact (mem_gallaiD_iff _ _).mpr ⟨_,near_perfect_edge_max hm' hnear,
    by rw [hall]; exact notMem_erase _ _⟩

end MAP.Endpoint
