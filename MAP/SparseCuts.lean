/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.SparseCutsCore
public import MAP.LaminarCover

/-!
# Hitting all designated cuts with medium links

The oriented shores form a laminar family. A medium label crossing two
nested shores crosses every intermediate shore, so the laminar covering
lemma applies. Complementary shores need only one common hit.
-/

@[expose] public section
namespace MAP.Sparse

open Finset

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Network V F E} {x : E → ℝ} {t : ℝ} {A : Finset E}

theorem mark_designated (h3 : AtThree G x t A) (hn : Nonempty V) :
    ∃ M : Finset (Finset V), Laminar.IsLaminar M ∧ (∀ S ∈ M, Designated G x t A S) ∧
      (∀ S ∈ M, ∀ T ∈ Laminar.children M S,
        Disjoint (boundary G x t S) (boundary G x t T)) ∧
      ∃ Z ⊆ medium x t, Z.card ≤ M.card ∧
        ∀ S, Designated G x t A S → (boundary G x t S ∩ Z).Nonempty := by
  obtain ⟨r⟩ := hn
  have hl := h3.laminar r
  have hb (S) (hs : S ∈ shores G x t A r) : (boundary G x t S).Nonempty := by
    rw [← card_pos,(mem_shores.mp hs).1.2.2.1]
    decide
  obtain ⟨M,hm,Z,hz,hcover,hmem,hsep⟩ := Laminar.mark_cover hl
    (fun _ hs => (mem_shores.mp hs).1.1.1) hb (fun _ _ _ _ _ _ => boundary_interval)
  refine ⟨M,hl.mono hm,fun _ hs => (mem_shores.mp (hm hs)).1,hsep,Z,?_,hz,?_⟩
  · intro e he
    obtain ⟨S,_,heS⟩ := hmem e he
    exact (mem_inter.mp heS).2
  · intro S hs
    rw [inter_comm]
    by_cases hr : r ∈ S
    · rw [← boundary_compl (S := S)]
      exact hcover Sᶜ (mem_shores.mpr ⟨hs.compl,fun h => mem_compl.mp h hr⟩)
    · exact hcover S (mem_shores.mpr ⟨hs,hr⟩)

end MAP.Sparse
