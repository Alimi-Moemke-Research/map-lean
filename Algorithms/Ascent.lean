/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Descent
public import LocalGraph
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership

/-!
# Reconstructing the expansion along the contraction history

Read the history backwards, starting with the local expansion at its
terminal graph. Each subsequent step replaces the contracted root by
the local expansion. The guard keeps the intermediate lists bounded
on arbitrary inputs. On connected graphs the exact cost formula shows
that the guard leaves every computed list unchanged.
-/

@[expose] public section
namespace MAP.Backend

open Finset MAP.Backend.Separator MAP.Twins
open Cslib.Combinatorics.HamiltonianAndGallai
open Cslib.Complexity Turing.MultiTapeTM

/-- Keep only names declared at the current stage, with at most twice
the number of entries in the vertex list. -/
def boundNames (G : Cslib.Complexity.Graph) (zs : List ℕ) : List ℕ :=
  (zs.filter fun v => decide (v ∈ G.vertices)).take (G.vertices ++ G.vertices).length

theorem boundNames_eq {G : Cslib.Complexity.Graph} {zs : List ℕ} (conn : G.induced.Connected)
    (hs : zs ⊆ G.vertices) (hl : zs.length = G.distinctVertices.length + descentCost G) :
    boundNames G zs = zs := by
  have hn := descentCost_le G conn
  have hv : G.distinctVertices.length ≤ G.vertices.length := by
    rw [Graph.length_distinctVertices]
    exact List.toFinset_card_le _
  rw [boundNames,List.filter_eq_self.mpr (fun _ h => decide_eq_true (hs h))]
  exact List.take_of_length_le (by rw [List.length_append]; omega)

variable (merge : Cslib.Complexity.Graph → List ℕ → List ℕ)

/-- At a strict descent, merge the expansion of the next graph with
the local expansion, counting the contracted root only once. -/
def MergeSpec : Prop :=
  ∀ G : Cslib.Complexity.Graph, G.induced.Connected → stopTest G ≠ true →
    ∀ ys : List ℕ, (nextGraph G).vertices ⊆ ys → ys ⊆ (nextGraph G).vertices →
      IsFactorCritical (twinGraph (nextGraph G) ys).induced →
      G.vertices ⊆ merge G ys ∧ merge G ys ⊆ G.vertices ∧
      IsFactorCritical (twinGraph G (merge G ys)).induced ∧
      (merge G ys).length = (localNames G).length + (ys.length - 1)

def ascentStep (ys : List ℕ) (G : Cslib.Complexity.Graph) : List ℕ :=
  boundNames G (if stopTest G then localNames G else merge G ys)

def ascent (G : Cslib.Complexity.Graph) : List ℕ :=
  (descentHistory G).reverse.foldl (ascentStep merge) []

theorem ascent_stop (G : Cslib.Complexity.Graph) (hs : stopTest G = true) :
    ascent merge G = boundNames G (localNames G) := by
  rw [ascent,descentHistory_stop G hs]
  simp [ascentStep,hs]

theorem ascent_step (G : Cslib.Complexity.Graph) (conn : G.induced.Connected)
    (hs : stopTest G ≠ true) :
    ascent merge G = boundNames G (merge G (ascent merge (nextGraph G))) := by
  rw [ascent,descentHistory_step G conn hs,List.reverse_cons,List.foldl_append]
  simp only [List.foldl_cons,List.foldl_nil,ascentStep,ite_eq_right hs]
  rfl

variable {merge}

private theorem terminal_names (G : Cslib.Complexity.Graph) (conn : G.induced.Connected)
    (hs : stopTest G = true) :
    G.vertices ⊆ localNames G ∧ (localNames G).length = G.distinctVertices.length + descentCost G := by
  have he := (stopTest_spec G).mp hs
  constructor
  · intro v hv
    have h : (⟨v,hv⟩ : {j // j ∈ G.vertices}) ∈ decodeNames G (localNames G) := by
      rw [decode_localNames G conn,he]
      exact mem_univ _
    exact (mem_decodeNames G _).mp h
  · rw [localNames_length,he,card_univ,Graph.card_vertexSubtype,Graph.length_distinctVertices,
      descentCost_stop G hs]

private theorem merged_length (G : Cslib.Complexity.Graph) (conn : G.induced.Connected)
    (hs : stopTest G ≠ true) {ys zs : List ℕ}
    (hy : ys.length = (nextGraph G).distinctVertices.length + descentCost (nextGraph G))
    (hz : zs.length = (localNames G).length + (ys.length - 1)) :
    zs.length = G.distinctVertices.length + descentCost G := by
  have he : (nextGraph G).distinctVertices.length + (decodeNames G (localPlan G).1).card =
      G.distinctVertices.length + 1 := by
    rw [nextGraph,ite_eq_right hs]
    exact contract_distinct_length G _ (repVertex G conn) (repName_mem G conn).2
  have hn := (nextGraph_order G conn hs).1
  rw [localNames_length] at hz
  rw [descentCost_step G conn hs]
  omega

/-- The reconstruction uses all and only the declared names. Its exact
excess is the sum of all the local copy counts. -/
theorem ascent_spec (hm : MergeSpec merge) (G : Cslib.Complexity.Graph)
    (conn : G.induced.Connected) :
    G.vertices ⊆ ascent merge G ∧ ascent merge G ⊆ G.vertices ∧
    IsFactorCritical (twinGraph G (ascent merge G)).induced ∧
    (ascent merge G).length = G.distinctVertices.length + descentCost G := by
  by_cases hs : stopTest G = true
  · obtain ⟨hcov,hlen⟩ := terminal_names G conn hs
    have hsub := localNames_subset G conn
    rw [ascent_stop merge G hs,boundNames_eq conn hsub hlen]
    exact ⟨hcov,hsub,localNames_critical G conn,hlen⟩
  · obtain ⟨hcov,hsub,hc,hlen⟩ := ascent_spec hm (nextGraph G) (nextGraph_connected G conn)
    obtain ⟨hcov',hsub',hc',hl⟩ := hm G conn hs _ hcov hsub hc
    have hlen' := merged_length G conn hs hlen hl
    rw [ascent_step merge G conn hs,boundNames_eq conn hsub' hlen']
    exact ⟨hcov',hsub',hc',hlen'⟩
termination_by G.distinctVertices.length
decreasing_by exact nextGraph_decrease G conn hs

theorem ascent_budget (hm : MergeSpec merge) (G : Cslib.Complexity.Graph)
    (conn : G.induced.Connected) :
    Budget G.induced ((ascent merge G).length - G.distinctVertices.length) := by
  rw [(ascent_spec hm G conn).2.2.2,Nat.add_sub_cancel_left]
  exact descent_budget G conn

section Time

@[fun_prop] theorem boundNames_polytime :
    ComputableInPolyTime (fun x : Cslib.Complexity.Graph × List ℕ => boundNames x.1 x.2)
      (encProd encGraph encNames) encNames := by
  unfold boundNames
  fun_prop

theorem ascentStep_polytime
    (hm : ComputableInPolyTime (fun x : Cslib.Complexity.Graph × List ℕ => merge x.1 x.2)
      (encProd encGraph encNames) encNames) :
    ComputableInPolyTime (fun x : List ℕ × Cslib.Complexity.Graph => ascentStep merge x.1 x.2)
      (encProd encNames encGraph) encNames := by
  have hg := ComputableInPolyTime.snd encNames encGraph
  have hy := ComputableInPolyTime.fst encNames encGraph
  have hz := (stopTest_polytime.comp hg).ite (localNames_polytime.comp hg) (hm.comp (hg.prod hy))
  exact boundNames_polytime.comp (hg.prod hz)

private theorem member_size {α : Type} (enc : α ↪ List Bool)
    {l : List α} {x : α} (hx : x ∈ l) : (enc x).length ≤ (encList enc l).length := by
  have h := length_encList_sublist enc (List.singleton_sublist.mpr hx)
  rw [encList_cons,List.length_append,length_delimit] at h
  omega

/-- A common quadratic bound in the encoded history size, valid even
for disconnected graphs and arbitrary intermediate name lists. -/
private theorem boundNames_size {H : Cslib.Complexity.Graph}
    {l : List Cslib.Complexity.Graph} (hh : H ∈ l) (zs : List ℕ) :
    let n := (encList encGraph l).length
    (encNames (boundNames H zs)).length ≤ (2 * n) * (2 * n + 1) := by
  let n := (encList encGraph l).length
  have hH : (encGraph H).length ≤ n := member_size encGraph hh
  have hv : (encList encNat H.vertices).length ≤ n := by
    simp only [encGraph_apply,encGraphFields,length_encProd] at hH
    omega
  have hlen : (boundNames H zs).length ≤ 2 * n := by
    have := H.length_vertices_le_encGraph
    rw [boundNames,List.length_take,List.length_append]
    omega
  have he (v) (h : v ∈ boundNames H zs) : (encNat v).length ≤ n := by
    have hv' : v ∈ H.vertices :=
      of_decide_eq_true (List.mem_filter.mp (List.take_subset _ _ h)).2
    exact (member_size encNat hv').trans hv
  exact (length_encList_le encNat _ he).trans (Nat.mul_le_mul_right _ hlen)

/-- The polynomial-time bound for the reverse pass needs no correctness
hypothesis about the merging routine. -/
theorem ascent_polytime
    (hm : ComputableInPolyTime (fun x : Cslib.Complexity.Graph × List ℕ => merge x.1 x.2)
      (encProd encGraph encNames) encNames) :
    ComputableInPolyTime (ascent merge) encGraph encNames := by
  have hl := (ComputableInPolyTime.listReverse encGraph).comp descentHistory_polytime
  let n := fun G => (encList encGraph (descentHistory G).reverse).length
  have hn : PolyBounded (fun G => (encGraph G).length) n := hl.polyBounded_length
  let size := fun G => (2 * n G) * (2 * n G + 1)
  have hs : PolyBounded (fun G => (encGraph G).length) size :=
    .mul (.mul (.const 2) hn) (.add (.mul (.const 2) hn) (.const 1))
  refine (ComputableInPolyTime.foldl_spec (encA := encGraph) (step := ascentStep merge)
    hl (ComputableInPolyTime.const []) (ascentStep_polytime hm)
    (fun G _ zs => (encNames zs).length ≤ size G) ?_ ?_ hs (fun _ _ _ _ h => h)).1
  · intro G
    exact Nat.zero_le _
  · intro G consumed ys H hpre _
    exact boundNames_size (H := H) (l := (descentHistory G).reverse)
      (hpre.subset (by simp)) (if stopTest H then localNames H else merge H ys)

end Time

end MAP.Backend
