/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Assembly
public import MAP.Assignment
public import MAP.Reassign

/-! # Prescribing an edge across a confined component cut

The separator and the component family are given in the ambient graph.
The equality for the matching deficiency forces the initial assignment.
After changing this assignment within a minimal qualifying set, we can
choose the exact endpoint of the prescribed edge inside its component.
-/

@[expose] public section
namespace MAP.Matching

open Finset MAP.Separator
open Cslib.Combinatorics.HamiltonianAndGallai

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The external neighborhood of a vertex set in the ambient graph. -/
def neighborhood (G : SimpleGraph V) [DecidableRel G.Adj] (K : Finset V) : Finset V :=
  univ.filter fun v => v ∉ K ∧ ∃ x ∈ K, G.Adj v x

variable {G : SimpleGraph V} [DecidableRel G.Adj]
    {A C F K : Finset V} {D : Finset (Finset V)} {u v : V}

@[simp] theorem mem_neighborhood :
    u ∈ neighborhood G K ↔ u ∉ K ∧ ∃ v ∈ K, G.Adj u v := by
  simp [neighborhood]

/-- Realize a component assignment by adjacent vertices while specifying
one particular endpoint. -/
theorem prescribe_endpoint (g : ↥A → ↥D)
    (hg : ∀ a, a.val ∈ neighborhood G (g a).val)
    (b : ↥A) (hv : v ∈ (g b).val) (hadj : G.Adj b.val v) :
    ∃ x : ↥A → V, (∀ a, x a ∈ (g a).val) ∧ (∀ a, G.Adj a.val (x a)) ∧ x b = v := by
  have hex (a : ↥A) : ∃ w ∈ (g a).val, G.Adj a.val w ∧ (a = b → w = v) := by
    by_cases h : a = b
    · subst a
      exact ⟨v, hv, hadj, fun _ => rfl⟩
    · obtain ⟨w, hw, haw⟩ := (mem_neighborhood.mp (hg a)).2
      exact ⟨w, hw, haw, fun he => (h he).elim⟩
  choose x hx ha using hex
  exact ⟨x, hx, fun a => (ha a).1, (ha b).2 rfl⟩

/-- The allowed-edge conclusion of Lemma 3.1 for a given decomposition
with tight matching deficiency. Any edge leaving any component confined
to the minimal set F occurs in a maximum matching of G. -/
theorem prescribe
    (hp : (D : Set (Finset V)).PairwiseDisjoint id)
    (hac : Disjoint A C) (had : Disjoint A (D.biUnion id)) (hcd : Disjoint C (D.biUnion id))
    (hodd : ∀ L ∈ D, Odd L.card)
    (hexit : ∀ L ∈ D, ∀ w ∈ L, ∀ a, G.Adj w a → a ∉ L → a ∈ A)
    (hfc : ∀ L ∈ D, ∀ w ∈ L, ∃ M, IsEdgeMatching G M ∧ matchedFinset M = L.erase w)
    (hc : ∃ M, IsEdgeMatching G M ∧ matchedFinset M = C)
    (hcover : A ∪ C ∪ D.biUnion id = univ)
    (hcount : 2 * maxMatchingSize G + D.card = Fintype.card V + A.card)
    (hFA : F ⊆ A) (hmin : Minimal D (neighborhood G) F)
    (hK : K ∈ confined D (neighborhood G) F)
    (hv : v ∈ K) (hu : u ∉ K) (hadj : G.Adj u v) :
    ∃ M, IsMaxEdgeMatching G M ∧ s(u,v) ∈ M := by
  have hdis (L : Finset V) (hL : L ∈ D) : Disjoint A L :=
    had.mono_right (fun _ hw => mem_biUnion.mpr ⟨L, hL, hw⟩)
  have hne (L : Finset V) (hL : L ∈ D) : L.Nonempty := by
    obtain ⟨k, hk⟩ := hodd L hL
    exact card_pos.mp (by omega)
  obtain ⟨P, hP⟩ := exists_isMaxEdgeMatching G
  obtain ⟨f, hi, hmatch⟩ := separator_assignment hP.1 hp hdis hodd hexit (by rwa [hP.2])
  have hf (a : ↥A) : a.val ∈ neighborhood G (f a).val := by
    obtain ⟨w, hw, haw⟩ := hmatch a
    exact mem_neighborhood.mpr ⟨disjoint_left.mp (hdis _ (f a).property) a.property,
      w, hw, G.mem_edgeFinset.mp (hP.1.1 haw)⟩
  have huN : u ∈ neighborhood G K := mem_neighborhood.mpr ⟨hu, v, hv, hadj⟩
  have huF : u ∈ F := (mem_filter.mp hK).2 huN
  let b : ↥A := ⟨u, hFA huF⟩
  let d : ↥D := ⟨K, (mem_filter.mp hK).1⟩
  obtain ⟨g, hgi, hg, hgb⟩ := hmin.reassign hFA f hi hf b huF d hK huN
  have hvg : v ∈ (g b).val := by rw [hgb]; exact hv
  obtain ⟨x, hx, ha, heq⟩ := prescribe_endpoint g hg b hvg hadj
  obtain ⟨M, hM, hall⟩ := assemble_max hp hac had hcd hne hfc hc hcover hcount g hgi x hx ha
  have h := hall b
  rw [heq] at h
  exact ⟨M, hM, h⟩

end MAP.Matching
