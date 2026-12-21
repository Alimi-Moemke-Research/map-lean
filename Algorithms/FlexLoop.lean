/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FlexBackend
public import PieceBackend
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership

/-!
# Bounded iteration of the flexibility operation

Each state is a sublist of the fixed input keys. We build each candidate
graph from the input and the sublist after setting one flag. A successful
change strictly increases the number of exposable vertices. The loop
therefore needs at most one round for each distinct declared vertex.
Once the graph is factor-critical the remaining rounds leave it unchanged.
-/

@[expose] public section
namespace MAP.Backend

open Finset MAP.Backend.Separator MAP.Matching MAP.Flexibility
open Cslib.Combinatorics.HamiltonianAndGallai
open Cslib.Complexity Turing.MultiTapeTM

/-- Set a flag and restore the order of the original keys. -/
def addFlag (keys flags : List ℕ) (j : ℕ) : List ℕ :=
  keys.filter fun i => decide (i = j ∨ i ∈ flags)

variable {α : Type} (keys : α → List ℕ) (rootName : α → ℕ)
    (makeGraph : α → List ℕ → Cslib.Complexity.Graph)

/-- Recompute one graph per key. A previously selected key merely
repeats the current graph and cannot pass a nonterminal gain test. -/
def flexCandidates (x : α) (flags : List ℕ) : Candidates :=
  (keys x).map fun j => (j,makeGraph x (addFlag (keys x) flags j))

/-- The state consists only of the selected keys. -/
def flexStep (x : α) (flags : List ℕ) : List ℕ :=
  if criticalTest (makeGraph x flags) then flags
  else addFlag (keys x) flags
    (chooseFlag (makeGraph x flags) (rootName x) (flexCandidates keys makeGraph x flags))

/-- No matching or cost vector is supplied to the algorithm. -/
def flexLoop (x : α) : List ℕ :=
  (flexStep keys rootName makeGraph x)^[(makeGraph x []).distinctVertices.length] []

/-- A bound on every intermediate state, including malformed inputs. -/
theorem flexIterate_sublist (x : α) (n : ℕ) :
    ((flexStep keys rootName makeGraph x)^[n] []).Sublist (keys x) := by
  induction n with
  | zero => exact List.nil_sublist _
  | succ n ih =>
    rw [Function.iterate_succ_apply',flexStep]
    split
    · exact ih
    · exact List.filter_sublist

theorem flexLoop_sublist (x : α) :
    (flexLoop keys rootName makeGraph x).Sublist (keys x) :=
  flexIterate_sublist keys rootName makeGraph x _

section Time

variable {encIn : α ↪ List Bool}

@[fun_prop] theorem addFlag_polytime :
    ComputableInPolyTime (fun x : (List ℕ × List ℕ) × ℕ => addFlag x.1.1 x.1.2 x.2)
      (encProd (encProd encNames encNames) encNat) encNames := by
  unfold addFlag
  fun_prop

variable (hkeys : ComputableInPolyTime keys encIn encNames)
    (hroot : ComputableInPolyTime rootName encIn encNat)
    (hgraph : ComputableInPolyTime (fun p : α × List ℕ => makeGraph p.1 p.2)
      (encProd encIn encNames) encGraph)
include hkeys hgraph

theorem flexCandidates_polytime :
    ComputableInPolyTime (fun x : α × List ℕ => flexCandidates keys makeGraph x.1 x.2)
      (encProd encIn encNames) encCandidates := by
  have hp := ComputableInPolyTime.fst (encProd encIn encNames) encNat
  have hj := ComputableInPolyTime.snd (encProd encIn encNames) encNat
  have ha := addFlag_polytime.comp (((hkeys.comp hp.fst').prod hp.snd').prod hj)
  have hg := hgraph.comp (hp.fst'.prod ha)
  exact ComputableInPolyTime.mapWithInput
    (encA := encNat) (encB := encProd encNat encGraph)
    (list := fun p : α × List ℕ => keys p.1)
    (f := fun (p : α × List ℕ) (j : ℕ) => (j,makeGraph p.1 (addFlag (keys p.1) p.2 j)))
    (hkeys.comp (ComputableInPolyTime.fst encIn encNames)) (hj.prod hg)

include hroot

theorem flexStep_polytime :
    ComputableInPolyTime (fun x : α × List ℕ => flexStep keys rootName makeGraph x.1 x.2)
      (encProd encIn encNames) encNames := by
  have hx := ComputableInPolyTime.fst encIn encNames
  have hs := ComputableInPolyTime.snd encIn encNames
  have hc := flexCandidates_polytime keys makeGraph hkeys hgraph
  have hj := chooseFlag_polytime.comp ((hgraph.prod (hroot.comp hx)).prod hc)
  have ha := addFlag_polytime.comp (((hkeys.comp hx).prod hs).prod hj)
  exact ComputableInPolyTime.ite (criticalTest_polytime.comp hgraph) hs ha

/-- The iteration count is computed from the initial graph. The original
key list bounds the binary encoding length of every state. -/
theorem flexLoop_polytime :
    ComputableInPolyTime (flexLoop keys rootName makeGraph) encIn encNames := by
  have hg := hgraph.comp (g := fun x => (x,[]))
    (encIn := encIn) (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const []))
  have hv := Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp hg
  have hn := (ComputableInPolyTime.length encNat (encL := encNames)).comp hv
  refine ComputableInPolyTime.iterateWith (par := fun x : α => x)
    (step := flexStep keys rootName makeGraph) (init := fun _ => [])
    (count := fun x => (makeGraph x []).distinctVertices.length)
    ComputableInPolyTime.id' hn (ComputableInPolyTime.const [])
    (flexStep_polytime keys rootName makeGraph hkeys hroot hgraph)
    hkeys.polyBounded_length ?_
  exact fun x k _ => length_encList_sublist encNat
    (flexIterate_sublist keys rootName makeGraph x k)

end Time

section Correctness

variable {I : Type} (label : I → ℕ)

/-- Representation of a mathematical flag set by the selected input keys. -/
def flagNames (ks : List ℕ) (S : Finset I) : List ℕ :=
  ks.filter fun k => decide (k ∈ S.image label)

@[simp] theorem flagNames_empty (ks : List ℕ) : flagNames label ks ∅ = [] := by
  simp [flagNames]

theorem flagNames_insert [DecidableEq I] (ks : List ℕ) (S : Finset I) (j : I) :
    addFlag ks (flagNames label ks S) (label j) = flagNames label ks (insert j S) := by
  apply List.filter_congr
  intro i hi
  simp [flagNames,hi]

theorem mem_flagNames (ks : List ℕ) (S : Finset I) (j : I)
    (hj : label j ∈ ks) (hinj : Function.Injective label) :
    label j ∈ flagNames label ks S ↔ j ∈ S := by
  simp only [flagNames,List.mem_filter,decide_eq_true_eq,and_iff_right hj]
  constructor
  · intro h
    obtain ⟨i,hi,he⟩ := mem_image.mp h
    exact hinj he ▸ hi
  · exact mem_image_of_mem _

variable [DecidableEq I] {vs : List ℕ} (edges : Finset I → List (ℕ × ℕ))
    (root : {i // i ∈ vs}) {P : Finset (Sym2 {i // i ∈ vs})} (x : α)
    (hkeys : ∀ k, k ∈ keys x ↔ ∃ j, label j = k)
    (hroot : rootName x = root.val)
    (hgraph : ∀ S, makeGraph x (flagNames label (keys x) S) =
      Cslib.Complexity.Graph.mk vs (edges S))
    (hmono : Monotone (flagGraph vs edges))
    (hc : (flagGraph vs edges ∅).Connected)
    (hM : IsEdgeMatching (flagGraph vs edges ∅) P)
    (hone : 2 * P.card + 1 = Fintype.card {i // i ∈ vs})
    (hm : root ∉ matchedFinset P)
    (hop : SuppliesEdge (flagGraph vs edges) P root)

include hkeys hgraph in
theorem flexCandidates_spec (S : Finset I) (c : ℕ × Cslib.Complexity.Graph) :
    c ∈ flexCandidates keys makeGraph x (flagNames label (keys x) S) ↔
      ∃ j, c = (label j,⟨vs,edges (insert j S)⟩) := by
  rw [flexCandidates,List.mem_map]
  constructor
  · rintro ⟨k,hk,rfl⟩
    obtain ⟨j,rfl⟩ := (hkeys k).mp hk
    exact ⟨j,by rw [flagNames_insert,hgraph]⟩
  · rintro ⟨j,rfl⟩
    exact ⟨label j,(hkeys _).mpr ⟨j,rfl⟩,by rw [flagNames_insert,hgraph]⟩

include hkeys hroot hgraph hmono hc hM hone hm hop

/-- At every nonterminal state the whole computation performs one
step of the structural flexibility construction. -/
theorem flexStep_spec (S : Finset I) (hn : ¬ IsFactorCritical (flagGraph vs edges S)) :
    ∃ j D F, Step (flagGraph vs edges) P root S j D F ∧
      flexStep keys rootName makeGraph x (flagNames label (keys x) S) =
        flagNames label (keys x) (insert j S) := by
  let G := Cslib.Complexity.Graph.mk vs (edges S)
  let cs := flexCandidates keys makeGraph x (flagNames label (keys x) S)
  have hle := hmono (empty_subset S)
  have hcomplete (j : I) (_ : j ∉ S) : (label j,⟨vs,edges (insert j S)⟩) ∈ cs :=
    (flexCandidates_spec keys makeGraph label edges x hkeys hgraph S _).mpr ⟨j,rfl⟩
  have hsound (c) (h : c ∈ cs) :=
    (flexCandidates_spec keys makeGraph label edges x hkeys hgraph S c).mp h
  obtain ⟨j,hj,hstep⟩ := chooseFlag_step edges label root cs hmono (edge_matching_mono hle hM)
    hone hm hop (hc.mono hle) hn hcomplete hsound
  refine ⟨j,_,_,hstep,?_⟩
  have htest := mt (criticalTest_spec G (hc.mono hle)).mp hn
  rw [flexStep,hgraph,hroot,ite_eq_right htest]
  change addFlag _ _ (chooseFlag G root cs) = _
  rw [hj,flagNames_insert]

/-- The number of vertices still outside the exposable set bounds
the remaining number of changes, starting at an arbitrary flag set. -/
theorem flexIterate_spec (n : ℕ) (S : Finset I)
    (hbound : Fintype.card {i // i ∈ vs} ≤ n + (gallaiD (flagGraph vs edges S)).card) :
    ∃ T, (flexStep keys rootName makeGraph x)^[n] (flagNames label (keys x) S) =
      flagNames label (keys x) T ∧ Run (flagGraph vs edges) P root S T := by
  induction n generalizing S with
  | zero =>
    refine ⟨S,rfl,.finish S ?_⟩
    by_contra hn
    obtain ⟨j,D,F,hs,_⟩ := flexStep_spec keys rootName makeGraph label edges root x
      hkeys hroot hgraph hmono hc hM hone hm hop S hn
    have hlt := hs.progress
    have hmax := card_le_univ (gallaiD (flagGraph vs edges (insert j S)))
    omega
  | succ n ih =>
    by_cases hcrit : IsFactorCritical (flagGraph vs edges S)
    · have htest := (criticalTest_spec (Cslib.Complexity.Graph.mk vs (edges S))
        (hc.mono (hmono (empty_subset S)))).mpr hcrit
      have hfixed : flexStep keys rootName makeGraph x (flagNames label (keys x) S) =
          flagNames label (keys x) S := by
        rw [flexStep,hgraph,ite_eq_left htest]
      exact ⟨S,Function.iterate_fixed hfixed _,.finish S hcrit⟩
    obtain ⟨j,D,F,hs,he⟩ := flexStep_spec keys rootName makeGraph label edges root x
      hkeys hroot hgraph hmono hc hM hone hm hop S hcrit
    have hlt := hs.progress
    obtain ⟨T,ht,hrun⟩ := ih (insert j S) (by omega)
    rw [Function.iterate_succ_apply,he]
    exact ⟨T,ht,.next hs hrun⟩

/-- The computed list represents the end of a completed flexibility run.
In particular its graph is factor-critical. The run can be used to
apply the charging theorem independently of the algorithm. -/
theorem flexLoop_spec :
    ∃ T, flexLoop keys rootName makeGraph x = flagNames label (keys x) T ∧
      Run (flagGraph vs edges) P root ∅ T ∧ IsFactorCritical (flagGraph vs edges T) := by
  have he := hgraph ∅
  rw [flagNames_empty] at he
  have hcount : (makeGraph x []).distinctVertices.length = Fintype.card {i // i ∈ vs} := by
    rw [he,Cslib.Complexity.Graph.length_distinctVertices,← Cslib.Complexity.Graph.card_vertexSubtype]
  obtain ⟨T,hT,hrun⟩ := flexIterate_spec keys rootName makeGraph label edges root x
    hkeys hroot hgraph hmono hc hM hone hm hop (Fintype.card {i // i ∈ vs}) ∅
    (Nat.le_add_right _ _)
  rw [flagNames_empty] at hT
  exact ⟨T,by rw [flexLoop,hcount,hT],hrun,hrun.critical⟩

/-- Factor-criticality of the graph returned by rebuilding from the raw flags. -/
theorem flexLoop_critical :
    IsFactorCritical (makeGraph x (flexLoop keys rootName makeGraph x)).induced := by
  obtain ⟨T,hT,_,hcrit⟩ := flexLoop_spec keys rootName makeGraph label edges root x
    hkeys hroot hgraph hmono hc hM hone hm hop
  rw [hT,hgraph]
  exact hcrit

end Correctness

end MAP.Backend
