/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FaceCutRows
public import CutWitness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Separation for the cut constraints

At a point with nonnegative numerators, give each free edge the common
denominator as its weight and each paid edge its own numerator. A cut
has negative slack exactly when its scaled capacity is smaller than
the scaled threshold. Whenever a violation exists, return its row.
-/

@[expose] public section
namespace MAP.Backend.Face

open Finset Turing.MultiTapeTM

def cutGraph (I : Input) (p : Point) : WCut.WGraph :=
  (I.1,(I.2.1.map fun e => (p.2,e.2)) ++
    ((I.2.2.zip p.1).map fun ez => (ez.2.toNat,ez.1.2)))

/-- Use a zero row to signal that every cut meets the threshold. -/
def cutSep (I : Input) (k : ℕ) (p : Point) : Row :=
  let G := cutGraph I p
  let q := k * p.2
  if WCut.testCut G q then ([],0) else cutRow I k (WCut.witness G q)

@[fun_prop] theorem cutGraph_polytime :
    ComputableInPolyTime (fun x : Input × Point => cutGraph x.1 x.2)
      (encProd encInput encPoint) WCut.encWGraph := by
  unfold cutGraph
  fun_prop

@[fun_prop] theorem cutSep_polytime :
    ComputableInPolyTime (fun x : (Input × ℕ) × Point => cutSep x.1.1 x.1.2 x.2)
      (encProd (encProd encInput encNat) encPoint) encRow := by
  have hi := ComputableInPolyTime.fst (encProd encInput encNat) encPoint
  have hp := ComputableInPolyTime.snd (encProd encInput encNat) encPoint
  have hg := cutGraph_polytime.comp (hi.fst'.prod hp)
  have hq := ComputableInPolyTime.binary_mul.comp (hi.snd'.prod hp.snd')
  have hw := WCut.witness_polytime.comp (hg.prod hq)
  have ht := WCut.testCut_polytime.comp (hg.prod hq)
  have hc := cutRow_polytime.comp (hi.prod hw)
  have h := ComputableInPolyTime.ite ht (ComputableInPolyTime.const ([],0)) hc
  exact h

theorem cutGraph_wf (I : Input) (h : Backend.Valid I) (p : Point) :
    WCut.WellFormed (cutGraph I p) := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
    exact ⟨(h.1.2 f hf).1,(h.1.2 f hf).2.1⟩
  · obtain ⟨⟨f,z⟩,hf,rfl⟩ := List.mem_map.mp he
    have hm := (List.of_mem_zip hf).1
    exact ⟨(h.2.2 f hm).1,(h.2.2 f hm).2.1⟩

private theorem free_capacity (t : Table) (q : ℕ) (S : List ℕ) :
    (WCut.capacity (t.map fun e => (q,e.2)) S.toFinset : ℤ) =
      (t.map (cutFlag S)).sum * (q : ℤ) := by
  induction t with
  | nil => simp [WCut.capacity]
  | cons e t ih =>
    simp only [WCut.capacity,List.map_cons,List.sum_cons,Nat.cast_add] at ih ⊢
    rw [ih,add_mul]
    by_cases h : e.2.1 ∈ S ↔ e.2.2 ∈ S <;> simp [cutFlag,h]

private theorem paid_capacity (t : Table) (x : Vec) (S : List ℕ)
    (hlen : x.length = t.length) (hn : ∀ i : Fin t.length, 0 ≤ x.getD i.val 0) :
    (WCut.capacity ((t.zip x).map fun ez => (ez.2.toNat,ez.1.2)) S.toFinset : ℤ) =
      dot (t.map (cutFlag S)) x := by
  rw [WCut.capacity,Nat.cast_list_sum,dot_eq (List.length_map _),← List.sum_ofFn]
  congr 1
  apply List.ext_getElem
  · simp [hlen]
  intro i hi _
  have ht : i < t.length := by simpa [hlen] using hi
  have hx : i < x.length := by rwa [hlen]
  have hxi : 0 ≤ x[i] := by simpa [List.getD,hx] using hn ⟨i,ht⟩
  simp [List.getD,hx,cutFlag,Int.toNat_of_nonneg hxi]

variable (I : Input) (k : ℕ) (p : Point) (hlen : p.1.length = I.2.2.length)
    (hn : ∀ i : Fin I.2.2.length, 0 ≤ p.1.getD i.val 0)

include hlen hn in
theorem slack_cutRow (S : List ℕ) :
    slack (cutRow I k S) p =
      (WCut.capacity (cutGraph I p).2 S.toFinset : ℤ) - (k * p.2 : ℕ) := by
  have hadd (a b : List WCut.WEdge) :
      WCut.capacity (a ++ b) S.toFinset = WCut.capacity a S.toFinset +
        WCut.capacity b S.toFinset := by simp [WCut.capacity]
  simp only [cutGraph,hadd,Nat.cast_add,Nat.cast_mul,free_capacity,
    paid_capacity _ _ S hlen hn,slack,cutRow]
  ring

include hlen hn in
theorem safe_cutRows :
    WCut.SafeAt (cutGraph I p) (k * p.2) ↔ ∀ r ∈ cutRows I k, 0 ≤ slack r p := by
  constructor
  · rintro hs r ⟨S,hS,hsub,rfl⟩
    rw [slack_cutRow I k p hlen hn,sub_nonneg,Int.ofNat_le]
    exact hs S.toFinset hS hsub
  · intro hs T ht hsub
    have hc := hs (cutRow I k T.toList)
      ⟨T.toList,by simpa using ht,by simpa [cutGraph] using hsub,rfl⟩
    rw [slack_cutRow I k p hlen hn,sub_nonneg,Int.ofNat_le,Finset.toList_toFinset] at hc
    exact hc

/-- The box check supplies nonnegative numerators before separation.
Only a negative answer needs to name an actual row. -/
theorem cutSep_spec (I : Input) (k : ℕ) (h : Backend.Valid I) (p : Point)
    (hlen : p.1.length = I.2.2.length) (_hp : 0 < p.2)
    (hn : ∀ i : Fin I.2.2.length, 0 ≤ p.1.getD i.val 0) :
    (0 ≤ slack (cutSep I k p) p ↔ ∀ r ∈ cutRows I k, 0 ≤ slack r p) ∧
    (slack (cutSep I k p) p < 0 → cutSep I k p ∈ cutRows I k) := by
  let G := cutGraph I p
  let q := k * p.2
  have hw := cutGraph_wf I h p
  have hs := safe_cutRows I k p hlen hn
  by_cases ht : WCut.testCut G q = true
  · have hc : cutSep I k p = ([],0) := ite_eq_left ht
    have hz : slack ([],0) p = 0 := by simp [slack,dot]
    rw [hc,hz]
    exact ⟨iff_of_true le_rfl (hs.mp ((WCut.testCut_spec G q hw).mp ht)),
      fun h => (lt_irrefl _ h).elim⟩
  have hb : ¬ WCut.SafeAt G q := mt (WCut.testCut_spec G q hw).mpr ht
  obtain ⟨hne,hsub,hcap⟩ := WCut.witness_spec G q hw hb
  have hc : cutSep I k p = cutRow I k (WCut.witness G q) := ite_eq_right ht
  have hv : slack (cutSep I k p) p < 0 := by
    rw [hc,slack_cutRow I k p hlen hn,sub_neg,Int.ofNat_lt]
    exact hcap
  exact ⟨iff_of_false (not_le_of_gt hv) (mt hs.mpr hb),fun _ => ⟨_,hne,hsub,hc⟩⟩

end MAP.Backend.Face
