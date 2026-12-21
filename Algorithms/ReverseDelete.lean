/- SPDX-License-Identifier: Apache-2.0 -/
module

public import SelectSolution
public import MinCut
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership

/-!
# Reverse deletion for labelled matching augmentation

Start with all paid keys. Visit them in input order and discard a key
exactly when the remaining links, together with the free edges, pass
the minimum cut test at threshold two. This companion algorithm
preserves feasibility. It has no approximation guarantee here.
-/

@[expose] public section
namespace MAP.Backend

open Finset Cslib.WeightedCut Cslib.Complexity Turing.MultiTapeTM

variable (I : Input) (xs : List ℕ)

/-- Every retained label contributes one edge occurrence. -/
def unitPairs : List (ℕ × ℕ) :=
  I.2.1.map Prod.snd ++ (I.2.2.filter fun e => decide (e.1 ∈ xs)).map Prod.snd

def unitGraph : WCut.WGraph :=
  (I.1,(unitPairs I xs).map fun e => (1,e))

def solutionTest : Bool := WCut.testCut (unitGraph I xs) 2

def pruneStep (k : ℕ) : List ℕ :=
  let ys := xs.filter fun j => decide (j ≠ k)
  if solutionTest I ys then ys else xs

def prune : List ℕ :=
  let keys := I.2.2.map Prod.fst
  keys.foldl (pruneStep I) keys

variable (h : Valid I)

include h in
theorem unitGraph_wellFormed : WCut.WellFormed (unitGraph I xs) := by
  intro e he
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
  rcases List.mem_append.mp hp with hf | hp
  · obtain ⟨f,hrow,rfl⟩ := List.mem_map.mp hf
    exact ⟨(h.1.2 f hrow).1,(h.1.2 f hrow).2.1⟩
  obtain ⟨e,hrow,rfl⟩ := List.mem_map.mp hp
  have he' := h.2.2 e (List.mem_filter.mp hrow).1
  exact ⟨he'.1,he'.2.1⟩

private theorem unit_capacity (es : List (ℕ × ℕ)) (T : Finset (Vtx I)) :
    WCut.capacity (es.map fun e => (1,e)) (T.image Subtype.val) = rawCap I.1 es T := by
  induction es with
  | nil => rfl
  | cons p es ih =>
    unfold WCut.capacity rawCap at *
    simp only [List.map_cons,List.sum_cons,List.countP_cons,decide_eq_true_eq,ih,Nat.add_comm]

/-- The original four-cut test counts two units per free or purchased label. -/
private theorem rawCap_double (T : Finset (Vtx I)) :
    rawCap I.1 (scaledGraph I xs []).edges T = 2 * rawCap I.1 (unitPairs I xs) T := by
  simp [rawCap,scaledGraph,unitPairs,List.countP_append]
  omega

private theorem cut_names (T : Finset (Vtx I)) :
    IsNonTrivialCut T ↔ (T.image Subtype.val).Nonempty ∧ T.image Subtype.val ⊂ I.1.toFinset := by
  have hs : T.image Subtype.val ⊆ I.1.toFinset := by
    intro i hi
    obtain ⟨v,_,rfl⟩ := mem_image.mp hi
    exact List.mem_toFinset.mpr v.property
  rw [image_nonempty]
  refine and_congr_right (fun _ => ⟨fun ht => ⟨hs,fun h => ht ?_⟩,fun ht he => ht.2 ?_⟩)
  · apply eq_univ_of_forall
    intro v
    obtain ⟨u,hu,huv⟩ := mem_image.mp (h (List.mem_toFinset.mpr v.property))
    exact (Subtype.ext huv : u = v) ▸ hu
  · intro j hj
    exact mem_image.mpr ⟨⟨j,List.mem_toFinset.mp hj⟩,he.symm ▸ mem_univ _,rfl⟩

theorem solutionTest_spec :
    solutionTest I xs = true ↔ (network I h).Feasible (selection I.2.2 xs) := by
  rw [solutionTest,WCut.testCut_spec _ _ (unitGraph_wellFormed I xs h),
    ← scaledTest_feasible I h xs]
  change WCut.SafeAt (unitGraph I xs) 2 ↔ fourCut ⟨I.1,(scaledGraph I xs []).edges⟩ = true
  rw [fourCut_spec _ _ (scaledGraph_valid I xs [] h)]
  constructor
  · intro hs T ht
    obtain ⟨hn,hp⟩ := (cut_names I T).mp ht
    rw [rawCap_double,← unit_capacity]
    exact Nat.mul_le_mul_left 2 (hs _ hn hp)
  · intro hs S hn hp
    let T := (univ : Finset (Vtx I)).filter fun v => v.val ∈ S
    have he : T.image Subtype.val = S := by
      ext i
      constructor
      · intro hi
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
        exact (mem_filter.mp hv).2
      exact fun hi => mem_image.mpr ⟨⟨i,List.mem_toFinset.mp (hp.1 hi)⟩,
        mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩
    have ht := hs T ((cut_names I T).mpr (by rw [he]; exact ⟨hn,hp⟩))
    rw [rawCap_double,← unit_capacity,he] at ht
    change 2 ≤ WCut.capacity ((unitPairs I xs).map fun e => (1,e)) S
    omega

theorem pruneStep_sublist (k : ℕ) : (pruneStep I xs k).Sublist xs := by
  unfold pruneStep
  dsimp only
  split
  · exact List.filter_sublist
  exact List.Sublist.refl _

private theorem pruneFold_sublist (ks : List ℕ) :
    (ks.foldl (pruneStep I) xs).Sublist xs := by
  induction ks generalizing xs with
  | nil => exact List.Sublist.refl _
  | cons k ks ih => exact (ih _).trans (pruneStep_sublist I xs k)

theorem prune_sublist : (prune I).Sublist (I.2.2.map Prod.fst) := pruneFold_sublist _ _ _

@[fun_prop] theorem unitGraph_polytime :
    ComputableInPolyTime (fun x : Input × List ℕ => unitGraph x.1 x.2)
      (encProd encInput encNames) WCut.encWGraph := by
  unfold unitGraph unitPairs
  fun_prop

private theorem threshold_polytime (test : WCut.WGraph → ℕ → Bool)
    (ht : ComputableInPolyTime (fun x : WCut.WGraph × ℕ => test x.1 x.2)
      (encProd WCut.encWGraph encNat) encBool) :
    ComputableInPolyTime (fun x : Input × List ℕ => test (unitGraph x.1 x.2) 2)
      (encProd encInput encNames) encBool := by
  have two : ComputableInPolyTime (fun _ : Input × List ℕ => 2)
      (encProd encInput encNames) encNat := ComputableInPolyTime.const 2
  exact ht.comp (unitGraph_polytime.prod two)

@[fun_prop] theorem solutionTest_polytime :
    ComputableInPolyTime (fun x : Input × List ℕ => solutionTest x.1 x.2)
      (encProd encInput encNames) encBool := by
  unfold solutionTest
  exact threshold_polytime WCut.testCut WCut.testCut_polytime

@[fun_prop] theorem pruneStep_polytime :
    ComputableInPolyTime (fun x : (Input × List ℕ) × ℕ => pruneStep x.1.1 x.1.2 x.2)
      (encProd (encProd encInput encNames) encNat) encNames := by
  have hp := ComputableInPolyTime.fst (encProd encInput encNames) encNat
  have hy : ComputableInPolyTime
      (fun x : (Input × List ℕ) × ℕ => x.1.2.filter fun j => decide (j ≠ x.2))
      (encProd (encProd encInput encNames) encNat) encNames := by fun_prop
  exact ComputableInPolyTime.ite (solutionTest_polytime.comp (hp.fst'.prod hy)) hy hp.snd'

/-- The state after each prefix is a sublist of the original keys.
The encoding bound therefore holds even on malformed inputs. -/
@[fun_prop] theorem prune_polytime : ComputableInPolyTime prune encInput encNames := by
  have keys : ComputableInPolyTime (fun I : Input => I.2.2.map Prod.fst)
      encInput encNames := by fun_prop
  exact ComputableInPolyTime.foldlWith (encA := encNat) (step := pruneStep)
    ComputableInPolyTime.id' keys keys pruneStep_polytime keys.polyBounded_length
    (fun I i _ => length_encList_sublist encNat
      (pruneFold_sublist I _ ((I.2.2.map Prod.fst).take i)))

private theorem pruneFold_feasible (ks : List ℕ)
    (hx : (network I h).Feasible (selection I.2.2 xs)) :
    (network I h).Feasible (selection I.2.2 (ks.foldl (pruneStep I) xs)) := by
  induction ks generalizing xs with
  | nil => exact hx
  | cons k ks ih =>
    rw [List.foldl_cons]
    apply ih
    unfold pruneStep
    dsimp only
    split
    next ht => exact (solutionTest_spec I _ h).mp ht
    exact hx

theorem prune_spec (hi : (network I h).IsInstance) :
    (prune I).Nodup ∧ (∀ k ∈ prune I, k ∈ I.2.2.map Prod.fst) ∧
      (network I h).Feasible (selection I.2.2 (prune I)) := by
  have hsub := prune_sublist I
  exact ⟨h.2.1.sublist hsub,fun _ hk => hsub.subset hk,
    pruneFold_feasible I _ h _ (by rw [selection_all]; exact hi.2.2)⟩

end MAP.Backend
