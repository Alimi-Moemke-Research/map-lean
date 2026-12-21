/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.CycleJoinCore
public import MAP.JoinExtract
public import MAP.BridgeComponents
public import MAP.ForestPaths
import MAP.EvenCuts
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Components of a join together with the perfect free matching

Components are the classes of vertices that no cut avoiding the
matching and all purchased join labels separates. On each component
we count free pairs, free labels in the join, and paid labels in the join.
-/

@[expose] public section
noncomputable section
namespace MAP.CycleJoin

open Finset Cslib.Multigraph MAP.BridgeRank

variable {V F E I : Type} [Fintype V] [Fintype F] [Fintype E] [Fintype I]
    [DecidableEq V] [DecidableEq F] [DecidableEq E] [DecidableEq I]

def inside (p : I → Sym2 V) (L : Finset I) (D : Finset V) : Finset I := by
  classical
  exact L.filter fun i => ∀ v ∈ p i, v ∈ D

omit [Fintype I] [DecidableEq I] in
@[simp] theorem mem_inside {p : I → Sym2 V} {L : Finset I} {D : Finset V} {i : I} :
    i ∈ inside p L D ↔ i ∈ L ∧ ∀ v ∈ p i, v ∈ D := by
  classical
  simp [inside]

theorem local_cut (p : I → Sym2 V) (L : Finset I) (D : Finset V)
    (hc : edgeCut p D ∩ L = ∅) (S : Finset V) :
    edgeCut p (S ∩ D) ∩ L = edgeCut p S ∩ inside p L D := by
  ext i
  obtain ⟨a,b,he⟩ : ∃ a b, p i = s(a,b) := by
    obtain ⟨a,b⟩ := p i
    exact ⟨a,b,rfl⟩
  have hn : i ∉ edgeCut p D ∩ L := by simp [hc]
  simp only [mem_inter,mem_inside,EvenCuts.mem_cut_of_eq he,he,Sym2.mem_iff] at hn ⊢
  grind

variable (G : Network V F E) (J : Finset (F ⊕ E)) (D : Finset V)

abbrev cls := ↥(components G J.toRight)
abbrev vertices (i : cls G J) := shore G J.toRight i

def pairs := inside G.free univ D
def taken := inside G.free J.toLeft D
def paid := inside G.paid J.toRight D
def omitted := (pairs G D).card - (taken G J D).card
def surplus := (paid G J D).card - omitted G J D

/-- Connectivity uses all mandatory edges and just the paid labels of J. -/
structure Piece : Prop where
  ne : D.Nonempty
  free : edgeCut G.free D = ∅
  closed : edgeCut G.paid D ∩ J.toRight = ∅
  connected : ∀ S : Finset V, edgeCut G.free S = ∅ → edgeCut G.paid S ∩ J.toRight = ∅ →
    ∀ u ∈ D, ∀ v ∈ D, u ∈ S ↔ v ∈ S

omit [DecidableEq F] in
theorem piece (i : cls G J) : Piece G J (vertices G J i) := by
  obtain ⟨v,hv⟩ := part_onto G J.toRight i
  have h := fixed_shore G J.toRight i
  rw [fixed,disjSum_eq_empty] at h
  refine ⟨⟨v,(in_shore _ _ _ _).mpr hv⟩,h.1,h.2,?_⟩
  intro S hs hk u hu w hw
  have he := ((in_shore _ _ _ _).mp hu).trans ((in_shore _ _ _ _).mp hw).symm
  have hf : fixed G J.toRight S = ∅ := by rw [fixed,hs,hk]; rfl
  exact ⟨part_respects G J.toRight S hf u w he,part_respects G J.toRight S hf w u he.symm⟩

theorem split_join (S : Finset V) :
    (edgeCut (ends G) S ∩ J).card =
      (edgeCut G.free S ∩ J.toLeft).card + (edgeCut G.paid S ∩ J.toRight).card := by
  rw [← card_disjSum]
  congr 1
  rw [Half.cut_ends]
  ext i
  cases i <;> simp

theorem Piece.local_join (h : Piece G J D) (hj : Join.IsJoin (ends G) univ J)
    (S : Finset V) :
    ((edgeCut G.free S ∩ taken G J D).card + (edgeCut G.paid S ∩ paid G J D).card) % 2 =
      (S ∩ D).card % 2 := by
  have he := hj.odd (S ∩ D)
  rw [inter_univ,split_join,local_cut _ _ D (by rw [h.free,empty_inter]),local_cut _ _ D h.closed] at he
  exact he

omit [DecidableEq F] in
theorem Piece.count (h : Piece G J D) (hp : ∀ v, (incidence G.free v).card = 1) :
    D.card = 2 * (pairs G D).card := by
  have he := Forest.degree_sum G D
  have heq : Forest.edges G D = pairs G D := by ext f; simp [pairs,Forest.mem_edges]
  simpa only [heq,Forest.degree,hp,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,h.free,
    card_empty,add_zero] using he

theorem Piece.single (h : Piece G J D) (hj : Join.IsJoin (ends G) univ J)
    (v : V) (hv : v ∈ D) :
    ((incidence G.free v ∩ taken G J D).card + (incidence G.paid v ∩ paid G J D).card) % 2 = 1 := by
  have he := h.local_join G J D hj {v}
  rw [Forest.singleton_cut _ G.free_loopless,Forest.singleton_cut _ G.paid_loopless,
    inter_eq_left.mpr (singleton_subset_iff.mpr hv),card_singleton] at he
  exact he

abbrev active := univ.filter (fun i : cls G J => (paid G J (vertices G J i)).Nonempty)

omit [DecidableEq F] in
theorem vertices_disjoint {i j : cls G J} (h : i ≠ j) :
    Disjoint (vertices G J i) (vertices G J j) :=
  disjoint_left.mpr fun _ hi hj =>
    h (((in_shore _ _ _ _).mp hi).symm.trans ((in_shore _ _ _ _).mp hj))

omit [DecidableEq F] in
theorem paid_disjoint {i j : cls G J} (h : i ≠ j) :
    Disjoint (paid G J (vertices G J i)) (paid G J (vertices G J j)) := by
  apply disjoint_left.mpr
  intro e hi hj
  obtain ⟨v,hv⟩ : ∃ v, v ∈ G.paid e := by
    obtain ⟨a,b⟩ := G.paid e
    exact ⟨a,Sym2.mem_mk_left ..⟩
  exact disjoint_left.mp (vertices_disjoint G J h) ((mem_inside.mp hi).2 v hv)
    ((mem_inside.mp hj).2 v hv)

end MAP.CycleJoin
