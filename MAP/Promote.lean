/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.TightRowsCore
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Paying for one link and reducing the residual instance

The purchased label becomes a new mandatory label. The remaining paid
labels have a subtype as their index set, even in the presence of
parallel links. A coordinate of value at least one half pays for the
whole purchase in a factor-two budget.
-/

@[expose] public section
namespace MAP.Residual

open Finset MAP.TightRows Cslib.Multigraph Cslib.WeightedCut

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    (G : Network V F E) (a : E)

abbrev Rest (a : E) := {e : E // e ≠ a}

abbrev remaining (a : E) : Rest a ↪ E := Function.Embedding.subtype (· ≠ a)

def purchase : Network V (F ⊕ Unit) (Rest a) where
  free := Sum.elim G.free (fun _ => G.paid a)
  paid e := G.paid e.val
  free_loopless
    | .inl f => G.free_loopless f
    | .inr _ => G.paid_loopless a
  paid_loopless e := G.paid_loopless e.val

omit [DecidableEq E] [Fintype E] in
theorem not_remaining (P : Finset (Rest a)) : a ∉ P.map (remaining a) := by
  intro h
  obtain ⟨e,_,he⟩ := mem_map.mp h
  exact e.property he

theorem rest_univ : univ.map (remaining a) = univ.erase a := by
  ext e
  constructor
  · intro h
    obtain ⟨x,_,rfl⟩ := mem_map.mp h
    exact mem_erase.mpr ⟨x.property,mem_univ _⟩
  · intro h
    exact mem_map.mpr ⟨⟨e,(mem_erase.mp h).1⟩,mem_univ _,rfl⟩

theorem rest_lt : Fintype.card (Rest a) < Fintype.card E := by
  have he := card_erase_add_one (mem_univ a)
  rw [← rest_univ,card_map,card_univ,card_univ] at he
  omega

theorem free_after (S : Finset V) :
    (edgeCut (purchase G a).free S).card =
      (edgeCut G.free S).card + if a ∈ edgeCut G.paid S then 1 else 0 := by
  let T : Finset Unit := if a ∈ edgeCut G.paid S then univ else ∅
  have he : edgeCut (purchase G a).free S = (edgeCut G.free S).disjSum T := by
    ext e
    cases e with
    | inl f => simp [mem_edgeCut,purchase]
    | inr i =>
      simp only [Finset.inr_mem_disjSum]
      have hiff : Sum.inr i ∈ edgeCut (purchase G a).free S ↔ a ∈ edgeCut G.paid S := by
        rw [mem_edgeCut,mem_edgeCut]
        rfl
      rw [hiff]
      by_cases ha : a ∈ edgeCut G.paid S <;> simp [T,ha]
  rw [he,card_disjSum]
  by_cases ha : a ∈ edgeCut G.paid S <;> simp [T,ha]

omit [Fintype F] in
theorem paid_after (S : Finset V) :
    (edgeCut (purchase G a).paid S).map (remaining a) = (edgeCut G.paid S).erase a := by
  ext e
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_map.mp h
    refine mem_erase.mpr ⟨x.property,?_⟩
    rw [mem_edgeCut] at hx ⊢
    assumption
  · intro h
    obtain ⟨hne,he⟩ := mem_erase.mp h
    refine mem_map.mpr ⟨⟨e,hne⟩,?_,rfl⟩
    rw [mem_edgeCut] at he ⊢
    assumption

theorem safe_after {y : E → ℝ} {k : ℕ} (hy : Safe G y k) (hle : y a ≤ 1) :
    Safe (purchase G a) (fun e => y e.val) k := by
  intro S hs
  have old := hy S hs
  unfold capacity at old ⊢
  have hsum : (∑ e ∈ edgeCut (purchase G a).paid S, y e.val) =
      ∑ e ∈ (edgeCut G.paid S).erase a, y e := by
    rw [← paid_after, sum_map]
    rfl
  rw [free_after,hsum]
  by_cases ha : a ∈ edgeCut G.paid S
  · rw [ite_eq_left ha,Nat.cast_add,Nat.cast_one]
    linarith only [old,hle,add_sum_erase (edgeCut G.paid S) y ha]
  · rwa [ite_eq_right ha,Nat.add_zero,erase_eq_of_notMem ha]

theorem lift_after (P : Finset (Rest a)) (S : Finset V) :
    (edgeCut (purchase G a).free S).card + (edgeCut (purchase G a).paid S ∩ P).card =
      (edgeCut G.free S).card + (edgeCut G.paid S ∩ insert a (P.map (remaining a))).card := by
  have he : (edgeCut (purchase G a).paid S ∩ P).map (remaining a) =
      edgeCut G.paid S ∩ P.map (remaining a) := by
    rw [map_inter,paid_after]
    ext e
    simp only [mem_inter,mem_erase]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨fun eq => not_remaining a P (eq ▸ h.2),h.1⟩,h.2⟩⟩
  rw [free_after,← card_map (f := remaining a) (s := edgeCut (purchase G a).paid S ∩ P),he]
  by_cases ha : a ∈ edgeCut G.paid S
  · have eq : edgeCut G.paid S ∩ insert a (P.map (remaining a)) =
        insert a (edgeCut G.paid S ∩ P.map (remaining a)) := by
      ext e
      by_cases h : e = a <;> simp [h,ha]
    rw [eq,card_insert_of_notMem (fun h => not_remaining a P (mem_inter.mp h).2),ite_eq_left ha]
    omega
  · have eq : edgeCut G.paid S ∩ insert a (P.map (remaining a)) =
        edgeCut G.paid S ∩ P.map (remaining a) := by
      ext e
      by_cases h : e = a <;> simp [h,ha]
    rw [eq,ite_eq_right ha,Nat.add_zero]

theorem cost_after (c y : E → ℝ) (P : Finset (Rest a))
    (hca : 0 ≤ c a) (ha : 1 / 2 ≤ y a)
    (hp : (∑ e ∈ P, c e.val) ≤ 2 * ∑ e : Rest a, c e.val * y e.val) :
    (∑ e ∈ insert a (P.map (remaining a)), c e) ≤ 2 * ∑ e, c e * y e := by
  have he : (∑ e : Rest a, c e.val * y e.val) = ∑ e ∈ univ.erase a, c e * y e := by
    rw [← rest_univ,sum_map]
    rfl
  rw [he] at hp
  rw [sum_insert (not_remaining a P),sum_map,← add_sum_erase _ _ (mem_univ a)]
  change c a + (∑ e ∈ P, c e.val) ≤ _
  linarith only [hp,mul_le_mul_of_nonneg_left ha hca]

end MAP.Residual
