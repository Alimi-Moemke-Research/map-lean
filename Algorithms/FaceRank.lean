/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FaceCore
public import MAP.FaceBasis
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Rank bound on the recorded equations

Each new equation has nonzero slope in a direction that annihilates
all earlier equations. Reading the list from newest to oldest gives a
separating linear form at the start of every nonempty suffix.
-/

@[expose] public section
namespace MAP.Backend.Face

open Finset

/-- A list of rows together with the existence of integer witnesses
that certify independence at every insertion. -/
inductive Independent (n : ℕ) : List Vec → Prop
  | nil : Independent n []
  | cons {r : Vec} {rs : List Vec} (d : Vec) (hi : Independent n rs)
      (hl : r.length = n) (hne : dot r d ≠ 0) (hz : ∀ t ∈ rs, dot t d = 0) :
      Independent n (r :: rs)

namespace Independent

variable {n : ℕ} {rs : List Vec}

theorem width (hi : Independent n rs) : ∀ r ∈ rs, r.length = n := by
  induction hi with
  | nil => simp
  | cons _ _ hl _ _ ih =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl | h
    · exact hl
    · exact ih r h

private noncomputable def vector (n : ℕ) (r : Vec) : Fin n → ℝ :=
  fun i => r.getD i.val 0

private noncomputable def evaluate (n : ℕ) (d : Vec) : (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, x i * (d.getD i.val 0 : ℝ)
  map_add' := by intros; simp [add_mul,sum_add_distrib]
  map_smul' := by intros; simp [mul_sum,mul_assoc]

private theorem evaluate_eq {r : Vec} (d : Vec) (hr : r.length = n) :
    evaluate n d (vector n r) = (dot r d : ℝ) := by
  rw [dot_eq hr,Int.cast_sum]
  simp [evaluate,vector]

private theorem separates (hi : Independent n rs) :
    ∀ l x t, rs.map (vector n) = l ++ x :: t →
      ∃ φ : (Fin n → ℝ) →ₗ[ℝ] ℝ, φ x ≠ 0 ∧ ∀ y ∈ t, φ y = 0 := by
  induction hi with
  | nil => simp
  | @cons r rs d hi hl hne hz ih =>
    intro l x t he
    cases l with
    | nil =>
      simp only [List.map_cons,List.nil_append,List.cons.injEq] at he
      obtain ⟨rfl,rfl⟩ := he
      refine ⟨evaluate n d,?_,?_⟩
      · rw [evaluate_eq d hl]
        exact_mod_cast hne
      · intro y hy
        obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hy
        rw [evaluate_eq d (hi.width s hs),hz s hs,Int.cast_zero]
    | cons a l =>
      simp only [List.map_cons,List.cons_append,List.cons.injEq] at he
      exact ih l x t he.2

theorem length_le (hi : Independent n rs) : rs.length ≤ n := by
  simpa only [List.length_map,Fintype.card_fin] using
    MAP.Face.length_le_card (rs.map (vector n)) hi.separates

end Independent

end MAP.Backend.Face
