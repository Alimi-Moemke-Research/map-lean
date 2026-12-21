/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Data.Finset.Card

/-!
# Laminar families of shores
-/

@[expose] public section
namespace MAP.Laminar

open Finset

variable {V : Type} {L : Finset (Finset V)} {A : Finset V}

/-- Two members of a laminar family are disjoint or nested. -/
def IsLaminar (L : Finset (Finset V)) : Prop :=
  ∀ A ∈ L, ∀ B ∈ L, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A

theorem IsLaminar.mono {K : Finset (Finset V)} (hl : IsLaminar L) (h : K ⊆ L) :
    IsLaminar K :=
  fun _ ha _ hb => hl _ (h ha) _ (h hb)

theorem IsLaminar.insert [DecidableEq V] (hl : IsLaminar L)
    (ha : ∀ B ∈ L, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A) :
    IsLaminar (insert A L) := by
  intro X hx Y hy
  rcases mem_insert.mp hx with rfl|hx' <;> rcases mem_insert.mp hy with rfl|hy'
  · exact .inr (.inl Subset.rfl)
  · exact ha _ hy'
  · rcases ha _ hx' with hd|h|h
    · exact .inl hd.symm
    · exact .inr (.inr h)
    · exact .inr (.inl h)
  · exact hl _ hx' _ hy'

end MAP.Laminar
