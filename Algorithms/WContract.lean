/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WeightedData
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership

/-!
# Contracting a pair of vertices in a weighted graph

Replace every occurrence of t in an endpoint by s. Keep the order and
weights of all rows, including loops. The cuts on the resulting graph
correspond to the original cuts that keep s and t together.
-/

@[expose] public section
namespace MAP.Backend.WCut

open Finset Cslib.Complexity Turing.MultiTapeTM

def rename (t s v : ℕ) : ℕ := if v = t then s else v

def contract (G : WGraph) (t s : ℕ) : WGraph :=
  (G.1.filter fun v => decide (v ≠ t),
   G.2.map fun e => (e.1,rename t s e.2.1,rename t s e.2.2))

section Rows

variable (G : WGraph) (t s : ℕ)

@[simp] theorem mem_contract_vertices {v : ℕ} :
    v ∈ (contract G t s).1 ↔ v ∈ G.1 ∧ v ≠ t := by
  simp [contract]

theorem contract_vertices_sublist : (contract G t s).1.Sublist G.1 :=
  List.filter_sublist

@[simp] theorem contract_weights :
    (contract G t s).2.map Prod.fst = G.2.map Prod.fst := by
  rw [contract,List.map_map]
  rfl

@[simp] theorem contract_edges_length : (contract G t s).2.length = G.2.length :=
  List.length_map _

end Rows

variable {G : WGraph} {t s k : ℕ}

theorem contract_length_lt (ht : t ∈ G.1) :
    (contract G t s).1.length < G.1.length := by
  exact List.length_filter_lt_length_iff_exists.mpr ⟨t,ht,by simp⟩

/-- Each endpoint of a contracted row is its old endpoint or a declared
vertex. This also applies to rows with undeclared original endpoints. -/
theorem contract_source {e : WEdge} (hs : s ∈ G.1) (he : e ∈ (contract G t s).2) :
    ∃ f ∈ G.2, e.1 = f.1 ∧ (e.2.1 ∈ G.1 ∨ e.2.1 = f.2.1) ∧
      (e.2.2 ∈ G.1 ∨ e.2.2 = f.2.2) := by
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  have src (v : ℕ) : rename t s v ∈ G.1 ∨ rename t s v = v := by
    by_cases h : v = t <;> simp [rename,h,hs]
  exact ⟨f,hf,rfl,src _,src _⟩

theorem mem_rename (hs : s ∈ G.1) (hne : s ≠ t) {v : ℕ} (hv : v ∈ G.1) :
    rename t s v ∈ (contract G t s).1 := by
  by_cases h : v = t <;> simp [rename,h,hs,hne,hv]

theorem WellFormed.contract (h : WellFormed G) (hs : s ∈ G.1) (hne : s ≠ t) :
    WellFormed (contract G t s) := by
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact ⟨mem_rename hs hne (h f hf).1,mem_rename hs hne (h f hf).2⟩

/-- Pull a cut back to the original graph, putting t on the side of s. -/
def liftShore (G : WGraph) (t s : ℕ) (T : Finset ℕ) : Finset ℕ :=
  G.1.toFinset.filter fun v => rename t s v ∈ T

@[simp] theorem mem_liftShore {T : Finset ℕ} {v : ℕ} :
    v ∈ liftShore G t s T ↔ v ∈ G.1 ∧ rename t s v ∈ T := by
  simp [liftShore]

theorem capacity_contract (h : WellFormed G) (t s : ℕ) (T : Finset ℕ) :
    capacity (contract G t s).2 T = capacity G.2 (liftShore G t s T) := by
  rw [contract,capacity,capacity,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  simp only [Function.comp_apply,mem_liftShore,(h e he).1,(h e he).2,true_and]

private theorem liftShore_proper {T : Finset ℕ} (ht : T ⊂ (contract G t s).1.toFinset) :
    liftShore G t s T ⊂ G.1.toFinset := by
  refine ⟨filter_subset _ _,fun h => ht.2 ?_⟩
  intro v hv
  obtain ⟨hvg,hne⟩ := (mem_contract_vertices _ _ _).mp (List.mem_toFinset.mp hv)
  have := (mem_liftShore.mp (h (List.mem_toFinset.mpr hvg))).2
  simpa only [rename,ite_eq_right hne] using this

private theorem liftShore_nonempty {T : Finset ℕ} (ht : T ⊆ (contract G t s).1.toFinset)
    (hn : T.Nonempty) : (liftShore G t s T).Nonempty := by
  obtain ⟨v,hv⟩ := hn
  obtain ⟨hvg,hne⟩ := (mem_contract_vertices _ _ _).mp (List.mem_toFinset.mp (ht hv))
  exact ⟨v,mem_liftShore.mpr ⟨hvg,by simpa only [rename,ite_eq_right hne] using hv⟩⟩

/-- A shore not separating the contracted pair is recovered by lifting
its restriction to the remaining vertices. -/
theorem liftShore_erase {S : Finset ℕ} (hS : S ⊆ G.1.toFinset)
    (hne : s ≠ t) (hts : t ∈ S ↔ s ∈ S) : liftShore G t s (S.erase t) = S := by
  ext v
  rw [mem_liftShore,mem_erase]
  have hv : v ∈ S → v ∈ G.1 := fun h => List.mem_toFinset.mp (hS h)
  by_cases h : v = t
  · subst v
    simpa [rename,hne,← hts] using and_iff_right_of_imp hv
  · simpa [rename,h] using and_iff_right_of_imp hv

/-- Contracting cannot destroy a lower bound on every nontrivial cut. -/
theorem SafeAt.contract (h : WellFormed G) (hg : SafeAt G k) (t s : ℕ) :
    SafeAt (contract G t s) k := by
  intro T hn ht
  rw [capacity_contract h]
  exact hg _ (liftShore_nonempty ht.1 hn) (liftShore_proper ht)

/-- If isolating t is a minimum cut separating t and s, it remains
to test all cuts in the graph contracting t into s. -/
theorem safe_contract (h : WellFormed G) (ht : t ∈ G.1) (hs : s ∈ G.1) (hne : s ≠ t)
    (hcut : ∀ S : Finset ℕ, ¬ (t ∈ S ↔ s ∈ S) → capacity G.2 {t} ≤ capacity G.2 S) :
    SafeAt G k ↔ k ≤ capacity G.2 {t} ∧ SafeAt (contract G t s) k := by
  constructor
  · intro hg
    refine ⟨hg _ (singleton_nonempty _) ?_,SafeAt.contract h hg t s⟩
    exact ⟨singleton_subset_iff.mpr (List.mem_toFinset.mpr ht),
      fun hsub => hne (mem_singleton.mp (hsub (List.mem_toFinset.mpr hs)))⟩
  rintro ⟨hc,hg⟩ S hn hsub
  by_cases hts : t ∈ S ↔ s ∈ S
  · have hl := liftShore_erase hsub.1 hne hts
    have hex : (S.erase t).Nonempty := by
      obtain ⟨v,hv⟩ := hn
      have hh : v ∈ liftShore G t s (S.erase t) := by rwa [hl]
      exact ⟨rename t s v,(mem_liftShore.mp hh).2⟩
    have hproper : S.erase t ⊂ (contract G t s).1.toFinset := by
      constructor
      · intro v hv
        obtain ⟨hvt,hvs⟩ := mem_erase.mp hv
        exact List.mem_toFinset.mpr ((mem_contract_vertices _ _ _).mpr
          ⟨List.mem_toFinset.mp (hsub.1 hvs),hvt⟩)
      · intro hh
        apply hsub.2
        intro v hv
        have hvg := List.mem_toFinset.mp hv
        rw [← hl,mem_liftShore]
        exact ⟨hvg,hh (List.mem_toFinset.mpr (mem_rename hs hne hvg))⟩
    have hsafe := hg _ hex hproper
    rwa [capacity_contract h,hl] at hsafe
  · exact hc.trans (hcut S hts)

@[fun_prop] theorem contract_polytime :
    ComputableInPolyTime (fun x : WGraph × ℕ × ℕ => contract x.1 x.2.1 x.2.2)
      (encProd encWGraph (encProd encNat encNat)) encWGraph := by
  unfold contract rename
  fun_prop

end MAP.Backend.WCut
