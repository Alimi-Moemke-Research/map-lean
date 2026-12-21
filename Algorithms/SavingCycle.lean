/- SPDX-License-Identifier: Apache-2.0 -/
module

public import SavingComponent
public import EndpointBackend

/-!
# An executable alternating cycle on endpoint names

For a proposed exit, compute a matching containing it and missing the
root. Restrict this matching to the component containing the exit in the
union with the original free pairs. Neither the old matching nor the
vertex numbering depends on the choice of exit.
-/

@[expose] public section
namespace MAP.Backend.Saving

open Finset MAP.Endpoint Cslib.Combinatorics.HamiltonianAndGallai
open Cslib.Complexity Turing.MultiTapeTM

def prescribed (I : Input) (A : List ℕ) (edge : ℕ × ℕ) : List ℕ × List (ℕ × ℕ) :=
  piece (endpointNames I A) (endpointPairs I A) (through (endpointGraph I A []) 0 edge) edge.1

@[fun_prop] theorem prescribed_polytime :
    ComputableInPolyTime (fun x : (Input × List ℕ) × ℕ × ℕ => prescribed x.1.1 x.1.2 x.2)
      (encProd (encProd encInput encNames) encEdge) encPiece := by
  have ha := ComputableInPolyTime.fst (encProd encInput encNames) encEdge
  have he := ComputableInPolyTime.snd (encProd encInput encNames) encEdge
  have hg := endpointGraph_polytime.comp (ha.prod (.const []))
  have hp := through_polytime.comp ((hg.prod (.const 0)).prod he)
  have ho := (endpointNames_polytime.comp ha).prod (endpointPairs_polytime.comp ha)
  exact piece_polytime.comp (ho.prod (hp.prod he.fst'))

variable (I : Input) (A : List ℕ) (h : Valid I) (hm : (network I h).FreeMatching)

set_option synthInstance.maxSize 512

include hm in
theorem pairs_matching (p q : EndpointPoint I A h) :
    (pointName I A h p,pointName I A h q) ∈ endpointPairs I A ∨
      (pointName I A h q,pointName I A h p) ∈ endpointPairs I A ↔
      s(p,q) ∈ matching (network I h) (decodeBlocks I A h) := by
  rw [mem_endpointPairs I A h hm,mem_endpointPairs I A h hm]
  constructor
  · rintro (⟨b,rfl,rfl⟩ | ⟨b,rfl,rfl⟩)
    · exact pair_mem _ _ b
    · rw [Sym2.eq_swap]
      exact pair_mem _ _ b
  · intro hm'
    obtain ⟨b,_,he⟩ := mem_image.mp hm'
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .inl ⟨b,rfl,rfl⟩
    · exact .inr ⟨b,rfl,rfl⟩

/-- Recover the component and the new matching on abstract endpoints,
with exact membership equivalences for both output lists. -/
theorem prescribed_spec (w v : EndpointPoint I A h)
    (hP : ∃ P, IsEdgeMatching
      (graph (network I h) (decodeBlocks I A h) hm (rowOrientation I h hm) ∅) P ∧
        matchedFinset P = univ.erase none ∧ s(w,v) ∈ P) :
    let output := prescribed I A (pointName I A h w,pointName I A h v)
    let M := matching (network I h) (decodeBlocks I A h)
    ∃ T : Finset (EndpointPoint I A h), ∃ N : Finset (Sym2 (EndpointPoint I A h)),
      (∀ p, pointName I A h p ∈ output.1 ↔ p ∈ T) ∧
      (∀ p q, (pointName I A h p,pointName I A h q) ∈ output.2 ∨
        (pointName I A h q,pointName I A h p) ∈ output.2 ↔ s(p,q) ∈ N) ∧
      w ∈ T ∧ none ∉ T ∧ (∀ p ∈ T, ∀ q, s(p,q) ∈ M → q ∈ T) ∧
      IsEdgeMatching (graph (network I h) (decodeBlocks I A h) hm (rowOrientation I h hm) ∅) N ∧
      matchedFinset N = T ∧ s(w,v) ∈ N ∧
      (∀ R : EndpointPoint I A h → Prop,
        (∀ a ∈ T, ∀ c, s(a,c) ∈ M ∨ s(a,c) ∈ N → (R a ↔ R c)) →
        ∀ a ∈ T, ∀ c ∈ T, R a ↔ R c) := by
  let key := endpointEquiv I A h hm
  let J := graph (network I h) (decodeBlocks I A h) hm (rowOrientation I h hm) ∅
  have adj (a b) : J.Adj a b ↔ (endpointGraph I A []).induced.Adj (key a) (key b) := by
    have hg := endpointGraph_adj I A [] h hm a b
    rw [show selection I.2.1 [] = ∅ by ext; simp] at hg
    exact hg.symm
  obtain ⟨P,hP',hc,he,hmem⟩ := through_spec (endpointGraph I A []) key adj hP
  have hM := matching_ok (network I h) (decodeBlocks I A h) hm (rowOrientation I h hm) ∅
  exact piece_spec key hM hP' (pairs_matching I A h hm) hmem
    (matching_misses_root _ _) hc he

end MAP.Backend.Saving
