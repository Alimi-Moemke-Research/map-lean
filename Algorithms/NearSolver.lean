/- SPDX-License-Identifier: Apache-2.0 -/
module

public import JainSolver
public import NearInput
public import NearHalf
public import ReserveGraph
public import HalfSolver
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Corollary C.1 for binary rational input

The two lists of reserved keys encode the integer part of the construction.
Jain rounding adds one copy of each selected key at a price scaled by three.
The half-integral solver then works on the original input.
-/

@[expose] public section
namespace MAP.Backend.Face

open Finset Cslib.Multigraph Cslib.WeightedCut Turing.MultiTapeTM

set_option maxHeartbeats 1300000

def supplement (I : Input) (p : Point) : List ℕ :=
  let u := reservedKeys I.2.2 p
  jain (((reserved I u.1 u.2,4),nearCosts p),nearPoint p)

def nearRound (z : Input × Point) : List ℕ :=
  let u := reservedKeys z.1.2.2 z.2
  roundHalf (z.1, halfKeys z.1.2.2 u.1 u.2 (supplement z.1 z.2))

theorem supplement_time :
    ComputableInPolyTime (fun z : Input × Point => supplement z.1 z.2)
      (encProd encInput encPoint) encNames := by
  have i := ComputableInPolyTime.fst encInput encPoint
  have p := ComputableInPolyTime.snd encInput encPoint
  have u := reservedKeys_polytime.comp (i.snd'.snd'.prod p)
  have j := reserved_polytime.comp (i.prod u)
  have k := ComputableInPolyTime.const (encIn := encProd encInput encPoint) (encOut := encNat) 4
  have he := jain_time.comp (((j.prod k).prod (nearCosts_polytime.comp p)).prod
    (nearPoint_polytime.comp p))
  exact he

theorem nearRound_time :
    ComputableInPolyTime nearRound (encProd encInput encPoint) encNames := by
  have i := ComputableInPolyTime.fst encInput encPoint
  have p := ComputableInPolyTime.snd encInput encPoint
  have u := reservedKeys_polytime.comp (i.snd'.snd'.prod p)
  have s := halfKeys_polytime.comp ((i.snd'.snd'.prod u).prod supplement_time)
  have he := roundHalf_polytime.comp (i.prod s)
  exact he

theorem supplement_spec (I : Input) (h : Backend.Valid I) (p : Point)
    (hp : p.1.length = I.2.2.length) (hd : 0 < p.2)
    (hx : (network I h).LPFeasible (decode I h p)) :
    let G := network I h
    let x := decode I h p
    let P := Backend.selection I.2.2 (supplement I p)
    (∀ e ∈ P, 0 < Near.amount (x e)) ∧
    (∑ e ∈ P, Near.cost (x e)) ≤ 2 * ∑ e, Near.cost (x e) * Near.amount (x e) ∧
    ∀ S, IsNonTrivialCut S → 4 ≤ (∑ _f ∈ edgeCut G.free S, (2 : ℕ)) +
      (∑ e ∈ edgeCut G.paid S, Near.reserve (x e)) + (edgeCut G.paid S ∩ P).card := by
  let G := network I h
  let x := decode I h p
  let u := reservedKeys I.2.2 p
  let J := reserved I u.1 u.2
  let hj := reserved_valid I h u.1 u.2
  have hr := reserve_decode I h p hp hd
  have he (S : Finset (Vtx J)) : (edgeCut (network J hj).free S).card =
      (∑ _f ∈ edgeCut G.free S, (2 : ℕ)) +
      ∑ e ∈ edgeCut G.paid S, Near.reserve (x e) := by
    rw [reserved_free I h u.1 u.2 S, reserved_sum I h u.1 u.2 x hr S, sum_const, smul_eq_mul]
    dsimp only [G]
    omega
  have ha (e : Entry J.2.2) : decode J hj (nearPoint p) e = Near.amount (x e) :=
    nearPoint_decode I h p hp hd e
  have hc (e : Entry J.2.2) : prices J hj (nearCosts p) e = 3 * Near.cost (x e) :=
    nearCosts_decode I h p hp hd e
  have hs : Allowed J hj 4 (nearPoint p) := by
    refine ⟨(nearPoint_length p).trans hp,hd,fun e => ?_,fun S hS => ?_⟩
    · rw [ha]; exact Near.amount_box (hx.1 e).2
    · unfold TightRows.capacity
      rw [he,Nat.cast_add,Nat.cast_sum,Nat.cast_sum]
      simp_rw [ha]
      exact Near.reserve_cut x G hx.2 S hS
  have hn : (nearCosts p).length = J.2.2.length := (nearCosts_length p).trans hp
  obtain ⟨_,_,hpos,hcost,hcut⟩ :=
    jain_spec J hj 4 (nearCosts p) hn (nearCosts_nonneg p) (nearPoint p) hs
  refine ⟨fun e hmem => ?_,?_,fun S hS => ?_⟩
  · rw [← ha e]
    exact hpos e hmem
  · simp only [hc,ha,mul_assoc,← mul_sum] at hcost
    change (∑ e ∈ Backend.selection J.2.2 (jain (((J,4),nearCosts p),nearPoint p)), Near.cost (x e)) ≤
      2 * ∑ e : Entry J.2.2, Near.cost (x e) * Near.amount (x e)
    linarith only [hcost]
  · have hh := hcut S hS
    rw [he S] at hh
    exact hh

/-- Corollary C.1, with no restriction on the mandatory edges. -/
theorem near_polytime :
    ComputableInPolyTime nearRound (encProd encInput encPoint) encNames ∧
    ∀ (I : Input) (h : Backend.Valid I) (p : Point),
      p.1.length = I.2.2.length → 0 < p.2 → (network I h).LPFeasible (decode I h p) →
      let ys := nearRound (I,p)
      let x := decode I h p
      ys.Nodup ∧ (∀ i ∈ ys, i ∈ I.2.2.map Prod.fst) ∧
      (network I h).Feasible (Backend.selection I.2.2 ys) ∧
      (ys.length : ℝ) ≤ 4 / 3 * ((∑ e, x e) + Near.D x - Near.B x) := by
  refine ⟨nearRound_time,?_⟩
  intro I h p hp hd hx
  let x := decode I h p
  let u := reservedKeys I.2.2 p
  let P := Backend.selection I.2.2 (supplement I p)
  let z := halfKeys I.2.2 u.1 u.2 (supplement I p)
  obtain ⟨hs,hc,ht⟩ := supplement_spec I h p hp hd hx
  have hh := fun e => (hx.1 e).2
  obtain ⟨ho,hf⟩ := halfKeys_spec I h u.1 u.2 (supplement I p) x (reserve_decode I h p hp hd)
  obtain ⟨hn,hsub,hfeas,_,hb⟩ := half_integral_polytime.2 I h z.1 z.2 (Near.point x P)
    (Near.point_feasible x P _ hh hs ht) (fun e => (Near.point_spec x P hh hs e).1) ho hf
  refine ⟨hn,hsub,hfeas,?_⟩
  change ((roundHalf (I,z.1,z.2)).length : ℝ) ≤ 4 / 3 * ((∑ e, x e) + Near.D x - Near.B x)
  linarith only [hb,Near.charge_sum (Near.point x P),Near.point_cost x P hx.1 hs hc]

end MAP.Backend.Face
