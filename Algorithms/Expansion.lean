/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Ascent
public import ProjectionBackend

/-!
# Polynomial-time true-twin expansion

Choose a separator, contract its region, and save the graph. Along the
reverse history expose one contracted representative and use the mate
of each other representative to choose its projection in the region.
The graph and its projection list are independent of all weights.
-/

@[expose] public section
namespace MAP.Backend

open Finset MAP.Backend.Separator MAP.Twins
open Cslib.Combinatorics.HamiltonianAndGallai
open Cslib.Complexity Turing.MultiTapeTM

variable (G : Cslib.Complexity.Graph)

def merge (ys : List ℕ) : List ℕ :=
  mergeNames G (localPlan G).1 ys (repName G) (localNames G)

theorem merge_spec : MergeSpec merge := by
  intro G conn hs ys hcov hy hc
  rw [nextGraph,ite_eq_right hs] at hcov hy hc
  obtain ⟨hb,hbX⟩ := repName_mem G conn
  have hby := hcov ((mem_contract_vertices G (localPlan G).1 (repName G)).mpr ⟨hb,.inl rfl⟩)
  have hX : (localPlan G).1 ⊆ localNames G := fun _ h => List.mem_append_left _ h
  obtain ⟨h1,h2⟩ := mergeNames_cover G _ _ _ _ hbX hX (localNames_subset G conn) hy hcov hc
  refine ⟨h1,h2,mergeNames_critical G _ _ _ _ hbX hX hy hby hc
    (localNames_critical G conn),?_⟩
  exact joinNames_length _ _ _ _ (List.mem_range.mpr (rootIndex_spec _ _ hby).1)

@[fun_prop] theorem merge_polytime :
    ComputableInPolyTime (fun x : Cslib.Complexity.Graph × List ℕ => merge x.1 x.2)
      (encProd encGraph encNames) encNames := by
  have g := ComputableInPolyTime.fst encGraph encNames
  have ys := ComputableInPolyTime.snd encGraph encNames
  exact mergeNames_polytime.comp
    ((((g.prod (localPlan_polytime.comp g).fst').prod ys).prod (repName_polytime.comp g)).prod
      (localNames_polytime.comp g))

def expansionNames := ascent merge G

def expansionGraph := twinGraph G (expansionNames G)

@[fun_prop] theorem expansionNames_polytime :
    ComputableInPolyTime expansionNames encGraph encNames :=
  ascent_polytime merge_polytime

@[fun_prop] theorem expansionGraph_polytime :
    ComputableInPolyTime expansionGraph encGraph encGraph := by
  unfold expansionGraph
  fun_prop

theorem expansionNames_spec (conn : G.induced.Connected) :
    G.vertices ⊆ expansionNames G ∧ expansionNames G ⊆ G.vertices ∧
      IsFactorCritical (expansionGraph G).induced ∧
      (expansionNames G).length = G.distinctVertices.length + descentCost G :=
  ascent_spec merge_spec G conn

/-- Projection of an encoded representative to its declared original vertex. -/
def expansionMap (conn : G.induced.Connected)
    (u : {i // i ∈ (expansionGraph G).vertices}) : {i // i ∈ G.vertices} :=
  ⟨nameAt (expansionNames G) u.val,(expansionNames_spec G conn).2.1
    (nameAt_mem _ ((twinGraph_vertex G _).mp u.property))⟩

theorem expansionMap_surjective (conn : G.induced.Connected) :
    Function.Surjective (expansionMap G conn) := by
  intro v
  obtain ⟨i,hi,he⟩ := List.getElem_of_mem ((expansionNames_spec G conn).1 v.property)
  refine ⟨⟨i,(twinGraph_vertex G _).mpr hi⟩,Subtype.ext ?_⟩
  change nameAt (expansionNames G) i = v.val
  simp [nameAt,hi,he]

/-- Theorem 4.1 on an explicitly encoded connected graph. The copy
count is computed along with the projection list. -/
theorem expansionGraph_spec (conn : G.induced.Connected) :
    IsFactorCritical (expansionGraph G).induced ∧ Function.Surjective (expansionMap G conn) ∧
    (∀ a b, (expansionGraph G).induced.Adj a b ↔ a ≠ b ∧
      (expansionMap G conn a = expansionMap G conn b ∨
        G.induced.Adj (expansionMap G conn a) (expansionMap G conn b))) ∧
    Fintype.card {i // i ∈ (expansionGraph G).vertices} =
      Fintype.card {i // i ∈ G.vertices} + descentCost G ∧ Budget G.induced (descentCost G) := by
  obtain ⟨_,_,hc,hl⟩ := expansionNames_spec G conn
  refine ⟨hc,expansionMap_surjective G conn,?_,?_,descent_budget G conn⟩
  · intro a b
    rw [show (expansionMap G conn a = expansionMap G conn b) ↔
      (expansionMap G conn a).val = (expansionMap G conn b).val from Subtype.ext_iff]
    exact twinGraph_adj G _ a b
  · exact (twinGraph_card G _).trans (hl.trans (by
      rw [Graph.length_distinctVertices,Graph.card_vertexSubtype]))

end MAP.Backend
