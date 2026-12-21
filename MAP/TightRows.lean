/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.TightRowsCore
import MAP.EvenCuts
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Uncrossing tight cut rows

Submodularity holds separately for each labelled edge. Equality of
total weighted capacities forces equality at every positive coordinate,
including when other coordinates vanish.
-/

@[expose] public section
namespace MAP.TightRows

open Finset Cslib.Multigraph Cslib.WeightedCut

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E] [DecidableEq V]
    [DecidableEq E] (G : Network V F E)

omit [Fintype E] [DecidableEq E] in
private theorem free_submod (S T : Finset V) :
    ((edgeCut G.free (S ∩ T)).card : ℝ) + (edgeCut G.free (S ∪ T)).card ≤
    ((edgeCut G.free S).card : ℝ) + (edgeCut G.free T).card := by
  have he := EvenCuts.cap_submod G.free (fun _ => 1) S T
  simp only [EvenCuts.cap,sum_const,smul_eq_mul,mul_one] at he
  exact_mod_cast he

omit [Fintype F] in
theorem row_submod (S T : Finset V) (e : E) :
    row G (S ∩ T) e + row G (S ∪ T) e ≤ row G S e + row G T e := by
  obtain ⟨a,b,he⟩ : ∃ a b, G.paid e = s(a,b) := by
    obtain ⟨a,b⟩ := G.paid e
    exact ⟨a,b,rfl⟩
  simp only [row,EvenCuts.mem_cut_of_eq he,mem_inter,mem_union]
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
    by_cases hc : a ∈ T <;> by_cases hd : b ∈ T <;>
      simp [ha,hb,hc,hd]

variable {G} {x : E → ℝ} {k : ℕ} {S T : Finset V}

theorem uncross (hx : ∀ e, 0 ≤ x e) (hs : Safe G x k)
    (hS : Tight G x k S) (hT : Tight G x k T)
    (hi : (S ∩ T).Nonempty) (hu : S ∪ T ≠ univ) :
    Tight G x k (S ∩ T) ∧ Tight G x k (S ∪ T) ∧
      ∀ e, 0 < x e → row G S e + row G T e = row G (S ∩ T) e + row G (S ∪ T) e := by
  have hn : IsNonTrivialCut (S ∩ T) :=
    ⟨hi,fun h => hS.1.2 (eq_univ_of_forall (fun v =>
      (mem_inter.mp (show v ∈ S ∩ T from h.symm ▸ mem_univ v)).1))⟩
  have hm : IsNonTrivialCut (S ∪ T) := ⟨hS.1.1.mono subset_union_left,hu⟩
  have hfree := free_submod G S T
  have hrow (e : E) (_ : e ∈ (univ : Finset E)) :
      row G (S ∩ T) e * x e + row G (S ∪ T) e * x e ≤
      row G S e * x e + row G T e * x e := by
    rw [← add_mul,← add_mul]
    exact mul_le_mul_of_nonneg_right (row_submod G S T e) (hx e)
  have he := sum_le_sum hrow
  rw [sum_add_distrib,sum_add_distrib] at he
  have h₁ := hs _ hn
  have h₂ := hs _ hm
  have h₃ := hS.2
  have h₄ := hT.2
  simp only [capacity_eq] at h₁ h₂ h₃ h₄
  refine ⟨⟨hn,?_⟩,⟨hm,?_⟩,?_⟩
  · rw [capacity_eq]
    linarith
  · rw [capacity_eq]
    linarith
  · intro e hp
    refine le_antisymm (le_of_not_gt fun hlt => ?_) (row_submod G S T e)
    have hlt' := mul_lt_mul_of_pos_right hlt hp
    rw [add_mul,add_mul] at hlt'
    have hstrict := sum_lt_sum hrow ⟨e,mem_univ _,hlt'⟩
    rw [sum_add_distrib,sum_add_distrib] at hstrict
    linarith

/-- The row identity holds on every collection of positive columns. -/
theorem uncross_on {E' : Type} (hx : ∀ e, 0 ≤ x e) (hs : Safe G x k)
    (r : V) (π : E' → E) (hp : ∀ e, 0 < x (π e)) :
    ∀ A ∈ oriented G x k r, ∀ B ∈ oriented G x k r, (A ∩ B).Nonempty →
      A ∩ B ∈ oriented G x k r ∧ A ∪ B ∈ oriented G x k r ∧
      (row G A ∘ π) + (row G B ∘ π) = (row G (A ∩ B) ∘ π) + (row G (A ∪ B) ∘ π) := by
  intro A hA B hB hi
  obtain ⟨ta,ra⟩ := (mem_oriented G x k).mp hA
  obtain ⟨tb,rb⟩ := (mem_oriented G x k).mp hB
  have hn : r ∉ A ∪ B := fun h => (mem_union.mp h).elim ra rb
  obtain ⟨ti,tu,hr⟩ := uncross hx hs ta tb hi (fun he => hn (he.symm ▸ mem_univ r))
  exact ⟨(mem_oriented G x k).mpr ⟨ti,fun h => ra (mem_inter.mp h).1⟩,
    (mem_oriented G x k).mpr ⟨tu,hn⟩,funext fun e => hr _ (hp e)⟩

theorem uncross_positive (hx : ∀ e, 0 < x e) (hs : Safe G x k) (r : V) :
    ∀ A ∈ oriented G x k r, ∀ B ∈ oriented G x k r, (A ∩ B).Nonempty →
      A ∩ B ∈ oriented G x k r ∧ A ∪ B ∈ oriented G x k r ∧
      row G A + row G B = row G (A ∩ B) + row G (A ∪ B) :=
  uncross_on (fun e => (hx e).le) hs r id hx

end MAP.TightRows
