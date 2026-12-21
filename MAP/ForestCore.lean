/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Spec
public import MAP.GallaiConnected

/-!
# Components of a labelled free forest

The forest hypothesis counts labels inside each connected component.
A component on r vertices must have exactly r − 1 labels. In particular
parallel copies are counted separately. No bound on degrees is assumed.
-/

@[expose] public section
namespace MAP.Forest

open Finset Cslib.Multigraph MAP.Gallai
open Cslib.Combinatorics.HamiltonianAndGallai

variable {V F E : Type} (G : Network V F E)

/-- The underlying simple graph of the free labels. -/
def graph : SimpleGraph V where
  Adj u v := ∃ f, G.free f = s(u,v)
  symm := ⟨by rintro u v ⟨f,h⟩; exact ⟨f,h.trans Sym2.eq_swap⟩⟩
  loopless := ⟨by
    rintro u ⟨f,h⟩
    exact G.free_loopless f (by rw [h,Sym2.mk_isDiag_iff])⟩

@[simp] theorem graph_adj {u v : V} :
    (graph G).Adj u v ↔ ∃ f, G.free f = s(u,v) := Iff.rfl

variable [Fintype F] [DecidableEq V]

instance : DecidableRel (graph G).Adj := fun u v =>
  inferInstanceAs (Decidable (∃ f, G.free f = s(u,v)))

def degree (v : V) : ℕ := (incidence G.free v).card

variable [Fintype V]

def edges (K : Finset V) : Finset F :=
  univ.filter fun f => ∀ v ∈ G.free f, v ∈ K


def parts : Finset (Finset V) := inducedCompFinsets (graph G) univ

def terminals : Finset V := univ.filter fun v => degree G v ≤ 1

def ends (K : Finset V) : Finset V := K ∩ terminals G

def IsForest : Prop := ∀ K ∈ parts G, (edges G K).card + 1 = K.card

def PathForest : Prop := IsForest G ∧ ∀ v, degree G v ≤ 2

theorem parts_cover : (parts G).biUnion id = univ := biUnion_components (graph G) univ

theorem parts_pairwise : (parts G : Set (Finset V)).PairwiseDisjoint id :=
  pairwise_components (graph G) univ

theorem part_exists (v : V) : ∃ K ∈ parts G, v ∈ K := by
  have hm : v ∈ (parts G).biUnion id := by rw [parts_cover]; exact mem_univ _
  exact mem_biUnion.mp hm

variable {G} {K L : Finset V} {u v : V} {f : F}

@[simp] theorem mem_edges : f ∈ edges G K ↔ ∀ v ∈ G.free f, v ∈ K := by simp [edges]

@[simp] theorem mem_terminals : v ∈ terminals G ↔ degree G v ≤ 1 := by simp [terminals]

@[simp] theorem mem_ends : v ∈ ends G K ↔ v ∈ K ∧ v ∈ terminals G := mem_inter

theorem part_unique (hK : K ∈ parts G) (hL : L ∈ parts G) (hu : u ∈ K) (hu' : u ∈ L) :
    K = L := by
  by_contra hn
  exact disjoint_left.mp (parts_pairwise G hK hL hn) hu hu'

theorem part_nonempty (hK : K ∈ parts G) : K.Nonempty :=
  (mem_inducedCompFinsets_props (graph G) univ hK).nonempty

theorem part_connected (hK : K ∈ parts G) : ((graph G).induce (K : Set V)).Connected :=
  (mem_inducedCompFinsets_props (graph G) univ hK).connected

theorem part_closed (hK : K ∈ parts G) (hu : u ∈ K) (he : G.free f = s(u,v)) : v ∈ K :=
  (mem_inducedCompFinsets_props (graph G) univ hK).closed _ hu _ (mem_univ _) ⟨f,he⟩

theorem edge_mem_of_incident (hK : K ∈ parts G) (hu : u ∈ K) (hf : u ∈ G.free f) :
    f ∈ edges G K := by
  obtain ⟨v,hv⟩ := Sym2.mem_iff_exists.mp hf
  apply mem_edges.mpr
  rw [hv]
  intro a ha
  rcases Sym2.mem_iff.mp ha with rfl | rfl
  · exact hu
  · exact part_closed hK hu hv

theorem same_part_iff (G : Network V F E) (v w : V) :
    (∃ K ∈ parts G, v ∈ K ∧ w ∈ K) ↔ (graph G).Reachable v w := by
  constructor
  · rintro ⟨K,hK,hv,hw⟩
    let out : (graph G).induce (K : Set V) →g graph G :=
      { toFun := Subtype.val, map_rel' := fun h => h }
    exact ((part_connected hK).preconnected ⟨v,hv⟩ ⟨w,hw⟩).map out
  · intro h
    obtain ⟨K,hK,hv⟩ := part_exists G v
    refine ⟨K,hK,hv,?_⟩
    obtain ⟨p⟩ := h
    have retain {a b} (q : (graph G).Walk a b) (ha : a ∈ K) : b ∈ K := by
      induction q with
      | nil => exact ha
      | cons h _ ih =>
        obtain ⟨f,hf⟩ := h
        exact ih (part_closed hK ha hf)
    exact retain p hv

/-- A component split by a cut supplies a crossing label of its own. -/
theorem split_exits (hK : K ∈ parts G) (S : Finset V)
    (hu : u ∈ K) (hv : v ∈ K) (hs : u ∈ S) (ht : v ∉ S) :
    ∃ f ∈ edgeCut G.free S, f ∈ edges G K := by
  by_contra hn
  let R := univ.filter fun t : (K : Set V) => t.val ∈ S
  have he : R = univ := by
    refine eq_univ_of_closed _ (part_connected hK)
      ⟨⟨u,hu⟩,mem_filter.mpr ⟨mem_univ _,hs⟩⟩ ?_
    intro a ha b hab
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    by_contra hb
    obtain ⟨f,hf⟩ := hab
    exact hn ⟨f,mem_edgeCut.mpr ⟨a.val,(mem_filter.mp ha).2,b.val,mem_compl.mpr hb,hf⟩,
      edge_mem_of_incident hK a.property (by rw [hf]; exact Sym2.mem_mk_left ..)⟩
  have hm : (⟨v,hv⟩ : (K : Set V)) ∈ R := he.symm ▸ mem_univ _
  exact ht (mem_filter.mp hm).2

end MAP.Forest
