/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.RevExchangeFlexibility

/-!
# Sink certificates for the computed flexibility steps

The separator test in the executable solver chooses a minimal
qualifying subset of the separator. For a bijective assignment, that
very subset is a sink of the exchange digraph. This also certifies the
choices made before a run is transported to the mathematical endpoint
graph.
-/

@[expose] public section
namespace MAP.RevExchange

open Finset Relation MAP.Separator MAP.Matching MAP.Flexibility
open Cslib.Combinatorics.HamiltonianAndGallai

variable {V : Type*} [DecidableEq V] {F : Finset V}

/-- Every reachable set contains the assignments of all its vertices
among its confined components, so minimality forces it to be all of F. -/
theorem sink_of_minimal {K : Type*} [DecidableEq K] {N : K → Finset V}
    {D : Finset K} {f : V → K} (hmin : Minimal D N F)
    (hi : Set.InjOn f F) (hf : F.image f = confined D N F) :
    Sink (fun a b => b ∈ N (f a)) F := by
  classical
  let R (a b : V) := b ∈ N (f a)
  have hc : Closed R F := by
    intro a ha b hb
    have hm : f a ∈ confined D N F := hf ▸ mem_image_of_mem f ha
    exact (mem_filter.mp hm).2 hb
  refine ⟨hmin.nonempty,hc,?_⟩
  intro u hu v hv
  let S := F.filter (ReflTransGen R u)
  have hs : S ⊆ F := filter_subset _ _
  have hn : S.Nonempty := ⟨u,mem_filter.mpr ⟨hu,.refl⟩⟩
  have hsub : S.image f ⊆ confined D N S := by
    intro L hL
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hL
    have hm : f a ∈ confined D N F := hf ▸ mem_image_of_mem f (hs ha)
    refine mem_filter.mpr ⟨(mem_filter.mp hm).1,?_⟩
    intro b hb
    exact mem_filter.mpr ⟨hc a (hs ha) b hb,(mem_filter.mp ha).2.tail hb⟩
  have hsize := card_le_card hsub
  rw [card_image_of_injOn (hi.mono (show (S : Set V) ⊆ F from hs))] at hsize
  have hfs : F ⊆ S := by
    by_contra ht
    exact (hmin.smaller S hn ⟨hs,ht⟩).not_ge hsize
  exact (mem_filter.mp (hfs hv)).2

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : Finset (Sym2 V)} {r : V} {D : Finset (Finset V)}

/-- The assignment is defined on the whole Gallai–Edmonds separator.
For each separator vertex its assigned component contains its actual
mate. The exchange works for every pair of deleted indices. -/
structure Certificate (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Finset (Sym2 V)) (D : Finset (Finset V)) (F : Finset V) : Prop where
  assignment : ∃ f : V → Finset V, Set.InjOn f (gallaiA G) ∧ (gallaiA G).image f = D ∧
    (∀ a ∈ gallaiA G, ∃ v ∈ f a, s(a,v) ∈ M) ∧
    (∀ a ∈ gallaiA G, ∀ v, s(a,v) ∈ M → v ∈ f a) ∧
    F.image f = confined D (neighborhood G) F ∧
    Sink (fun a b => b ∈ neighborhood G (f a)) F
  exchange : Exchanges (neighborhood G) F (confined D (neighborhood G) F)
  mate : ∀ a ∈ F, ∀ b ∈ F, ∀ v, s(b,v) ∈ M →
    ∃ Q, IsEdgeMatching G Q ∧
      matchedFinset Q = (F ∪ (confined D (neighborhood G) F).biUnion id) \ {a,v}

/-- Recover the full assignment from the near-perfect matching, then
identify its restriction to the given charge set by uniqueness of mates. -/
theorem certify_charge (hc : ChargeSet G M r D F)
    (hM : IsEdgeMatching G M) (hone : 2 * M.card + 1 = Fintype.card V)
    (hm : r ∉ matchedFinset M) : Certificate G M D F := by
  let H := confined D (neighborhood G) F
  have hr := (mem_gallaiD_iff G r).mpr ⟨M,near_perfect_edge_max hM hone,hm⟩
  let R := iterInducedNbh G (gallaiD G) (gallaiD G).card {r}
  have hR : R ∈ inducedCompFinsets G (gallaiD G) := mem_image.mpr ⟨r,hr,rfl⟩
  have hrR : r ∈ R := subset_iterInducedNbh G _ _ _ (mem_singleton_self _)
  obtain ⟨e,he⟩ := gallai_root_assignment hM hone hR hrR hm
  let f (a : V) := if ha : a ∈ gallaiA G then (e ⟨a,ha⟩).val else ∅
  have hf {a} (ha : a ∈ gallaiA G) : f a = (e ⟨a,ha⟩).val := dite_eq_left ha
  have hi : Set.InjOn f (gallaiA G) := by
    intro a ha b hb h
    rw [hf ha,hf hb] at h
    exact congrArg Subtype.val (e.injective (Subtype.ext h))
  have hall : (gallaiA G).image f = D := by
    symm
    apply eq_of_subset_of_card_le
    · intro L hL
      have h : L ∈ (inducedCompFinsets G (gallaiD G)).erase R :=
        mem_erase.mpr ⟨fun h => hc.avoids L hL (h ▸ hrR),hc.components hL⟩
      obtain ⟨a,ha⟩ := e.surjective ⟨L,h⟩
      exact mem_image.mpr ⟨a.val,a.property,(hf a.property).trans (congrArg Subtype.val ha)⟩
    · rw [card_image_of_injOn hi,hc.count]
  have hmatch (a) (ha : a ∈ gallaiA G) : ∃ v ∈ f a, s(a,v) ∈ M := by
    rw [hf ha]
    exact he ⟨a,ha⟩
  have hmate (a) (ha : a ∈ gallaiA G) (v) (hv : s(a,v) ∈ M) : v ∈ f a := by
    obtain ⟨w,hw,he'⟩ := hmatch a ha
    rw [edgeMatching_eq_of_mk_mem hM hv he']
    exact hw
  have hmem {a} (ha : a ∈ gallaiA G) : f a ∈ D := hall ▸ mem_image_of_mem f ha
  have hiF : Set.InjOn f F := hi.mono hc.separator
  have hH : F.image f = H := by
    apply eq_of_subset_of_card_le
    · intro K hK
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hK
      obtain ⟨p,hp⟩ := hc.assignment
      obtain ⟨v,hv,hev⟩ := hp ⟨a,ha⟩
      have hL := (p ⟨a,ha⟩).property
      have ha' := hc.separator ha
      have eq : f a = (p ⟨a,ha⟩).val := by
        by_contra hne
        have hd := Gallai.pairwise_components G _ (hc.components (hmem ha'))
          (hc.components (mem_filter.mp hL).1) hne
        exact disjoint_left.mp hd (hmate _ ha' _ hev) hv
      rw [eq]
      exact hL
    · rw [card_image_of_injOn hiF]
      exact hc.tight.le
  have hs := sink_of_minimal hc.minimal hiF hH
  have hn (a) (ha : a ∈ F) : a ∈ neighborhood G (f a) := by
    obtain ⟨v,hv,hev⟩ := hmatch a (hc.separator ha)
    have hsub := (mem_inducedCompFinsets_props G _ (hc.components (hmem (hc.separator ha)))).subset
    exact mem_neighborhood.mpr ⟨fun h => disjoint_left.mp hc.fresh (hsub h) ha,
      v,hv,G.mem_edgeFinset.mp (hM.1 hev)⟩
  have hx := exchange hs hiF hn
  rw [hH] at hx
  refine ⟨⟨f,hi,hall,hmatch,hmate,hH,hs⟩,hx,?_⟩
  intro a ha b hb v hv
  have hK : f b ∈ H := hH ▸ mem_image_of_mem f hb
  have hsub : H ⊆ inducedCompFinsets G (gallaiD G) :=
    (filter_subset _ _).trans hc.components
  refine inside (fun _ h _ h' hne => Gallai.pairwise_components G _ (hsub h) (hsub h') hne)
    ?_ (fun _ h => ((edmonds_gallai_decomposition G).2.1 _ (hsub h)).1)
    hx ha hK (hmate b (hc.separator hb) v hv)
  apply disjoint_left.mpr
  intro x hxf hxh
  obtain ⟨L,hL,hxL⟩ := mem_biUnion.mp hxh
  exact disjoint_left.mp hc.fresh ((mem_inducedCompFinsets_props G _ (hsub hL)).subset hxL) hxf

section Runs

variable {I : Type*} [DecidableEq I] {J : Finset I → SimpleGraph V}
    [∀ S, DecidableRel (J S).Adj] {S T : Finset I} {j : I}

/-- The certificate is for the given step, including its original
separator and component family. -/
theorem certify_step (hs : Step J M r S j D F)
    (hM : IsEdgeMatching (J S) M) (hone : 2 * M.card + 1 = Fintype.card V)
    (hm : r ∉ matchedFinset M) : Certificate (J S) M D F :=
  certify_charge hs.charge hM hone hm

/-- A flexibility run annotated by a sink certificate at each step. -/
inductive CertifiedRun (J : Finset I → SimpleGraph V) [∀ S, DecidableRel (J S).Adj]
    (M : Finset (Sym2 V)) (r : V) : Finset I → Finset I → Prop where
  | finish (S : Finset I) : IsFactorCritical (J S) → CertifiedRun J M r S S
  | next {S T : Finset I} {j : I} {D : Finset (Finset V)} {F : Finset V} :
      Step J M r S j D F → Certificate (J S) M D F →
      CertifiedRun J M r (insert j S) T → CertifiedRun J M r S T

/-- Annotate every step of a given run using the fixed matching. -/
theorem certify_run (run : Run J M r S T) (hM : ∀ U, IsEdgeMatching (J U) M)
    (hone : 2 * M.card + 1 = Fintype.card V) (hm : r ∉ matchedFinset M) :
    CertifiedRun J M r S T := by
  induction run with
  | finish U h => exact .finish U h
  | next hs _ ih => exact .next hs (certify_step hs (hM _) hone hm) ih

/-- Forgetting the certificates preserves both endpoints of the run. -/
theorem CertifiedRun.run (h : CertifiedRun J M r S T) : Run J M r S T := by
  induction h with
  | finish U h => exact .finish U h
  | next hs _ _ ih => exact .next hs ih

end Runs
end MAP.RevExchange
