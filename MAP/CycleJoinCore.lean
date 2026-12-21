/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.JoinDominantCore
public import MAP.Half
import MAP.ForestPaths
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Joins on the perfect matching and external paid labels

Paid labels parallel to matching edges are excluded from the join.
Each vertex has odd degree in the join, so the join has at least as
many labels as the perfect matching.
-/

@[expose] public section
noncomputable section
namespace MAP.CycleJoin

open Finset Cslib.Multigraph

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq F] [DecidableEq E] (G : Network V F E) (z : E → ℝ)

abbrev ends := Half.ends G

def external := univ.filter (fun e => 0 < z e ∧ ∀ f, G.paid e ≠ G.free f)

omit [Fintype V] [DecidableEq F] [DecidableEq E] in
@[simp] theorem mem_external {e : E} :
    e ∈ external G z ↔ 0 < z e ∧ ∀ f, G.paid e ≠ G.free f := by simp [external]

def Minimal (c : F ⊕ E → ℝ) (J : Finset (F ⊕ E)) : Prop :=
  ∀ K : Finset (F ⊕ E), Join.IsJoin (ends G) univ K → K.toRight ⊆ external G z →
    (∑ i ∈ J, c i) ≤ ∑ i ∈ K, c i

def Thin (J : Finset (F ⊕ E)) : Prop :=
  ∀ K ⊂ J, ¬ Join.IsJoin (ends G) univ K

omit [Fintype E] [DecidableEq F] [DecidableEq E] in
theorem perfect_card (hp : ∀ v, (incidence G.free v).card = 1) :
    Fintype.card V = 2 * Fintype.card F := by
  have h := Network.sum_singletons G.free G.free_loopless (fun _ => (1 : ℝ))
  simp only [Forest.singleton_cut G.free G.free_loopless,sum_const,nsmul_eq_mul,mul_one,
    hp,Nat.cast_one,card_univ] at h
  exact_mod_cast h

omit [Fintype E] [DecidableEq F] [DecidableEq E] in
theorem parity (hp : ∀ v, (incidence G.free v).card = 1) (S : Finset V) :
    (edgeCut G.free S).card % 2 = S.card % 2 := by
  have h := Forest.degree_sum G S
  simp only [Forest.degree,hp,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] at h
  omega

theorem join_card (hp : ∀ v, (incidence G.free v).card = 1)
    {J : Finset (F ⊕ E)} (hj : Join.IsJoin (ends G) univ J) :
    Fintype.card F ≤ J.card := by
  have hl (i) : ¬ (ends G i).IsDiag := by
    cases i with
    | inl f => exact G.free_loopless f
    | inr e => exact G.paid_loopless e
  have hs := Network.sum_singletons (ends G) hl (fun i => if i ∈ J then (1 : ℝ) else 0)
  simp only [sum_boole,filter_mem_eq_inter,univ_inter] at hs
  have hh (v : V) : (1 : ℝ) ≤ ((edgeCut (ends G) {v} ∩ J).card : ℝ) := by
    have := hj v
    rw [ite_eq_left (mem_univ _)] at this
    exact_mod_cast (show 1 ≤ (edgeCut (ends G) {v} ∩ J).card by omega)
  have hc := sum_le_sum (s := univ) (fun v _ => hh v)
  rw [hs,sum_const,nsmul_eq_mul,mul_one,card_univ,perfect_card G hp] at hc
  norm_num only [Nat.cast_mul,Nat.cast_ofNat] at hc
  exact_mod_cast (show (Fintype.card F : ℝ) ≤ J.card by linarith)

theorem thin_of_minimal (c : F ⊕ E → ℝ) (hc : ∀ i, 0 < c i)
    {J : Finset (F ⊕ E)} (hsub : J.toRight ⊆ external G z) (hmin : Minimal G z c J) :
    Thin G J := by
  intro K hK hk
  have hs : K.toRight ⊆ external G z :=
    fun _ h => hsub (mem_toRight.mpr (hK.1 (mem_toRight.mp h)))
  have hp := sum_pos (s := J \ K) (fun i _ => hc i) (sdiff_nonempty.mpr hK.2)
  have he := sum_sdiff (f := c) hK.1
  linarith only [he,hp,hmin K hk hs]

end MAP.CycleJoin
