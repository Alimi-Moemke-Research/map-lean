/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.SparseCore
public import MAP.LaminarBasisCore
public import MAP.EvenCuts
import MAP.Half
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Laminarity of the designated three-edge cuts

Giving the fixed edges capacity three lets us work on the original
vertex set. Every designated cut is a minimum cut in this integral
network. If two such cuts crossed, the capacity between two consecutive
sectors would be three halves.
-/

@[expose] public section
namespace MAP.Sparse

open Finset Cslib.Multigraph Cslib.WeightedCut

variable {V F E : Type} [Fintype F] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Network V F E} {x : E → ℝ} {t : ℝ} {A : Finset E}

private noncomputable def threeWeight (x : E → ℝ) (t : ℝ) (A : Finset E) : F ⊕ E → ℕ
  | .inl _ => 3
  | .inr e => (if e ∈ large x t ∪ A then 3 else 0) + (if e ∈ medium x t then 1 else 0)

variable [Fintype V] {S T U : Finset V}

private theorem threeWeight_cap (G : Network V F E) (x : E → ℝ) (t : ℝ)
    (A : Finset E) (S : Finset V) :
    EvenCuts.cap (Half.ends G) (threeWeight x t A) S =
      3 * fixed G x t A S + (boundary G x t S).card := by
  rw [Half.cap_ends]
  simp only [threeWeight,sum_add_distrib,← sum_filter,filter_mem_eq_inter,
    sum_const,smul_eq_mul,mul_one,fixed,boundary]
  omega

private theorem AtThree.safe (h3 : AtThree G x t A) :
    EvenCuts.Safe (Half.ends G) (threeWeight x t A) 3 := by
  intro S hs
  rw [threeWeight_cap]
  have := h3 S hs
  omega

private theorem Designated.tight (h : Designated G x t A S) :
    EvenCuts.Tight (Half.ends G) (threeWeight x t A) 3 S := by
  exact ⟨h.1,by rw [threeWeight_cap,h.2.1,h.2.2.1]⟩

theorem Designated.not_crossing (hS : Designated G x t A S) (hT : Designated G x t A T)
    (h3 : AtThree G x t A) : ¬ EvenCuts.Crossing S T := by
  intro h
  have := h.boundary h3.safe hS.tight hT.tight
  omega

omit [Fintype F] in
@[simp] theorem boundary_compl : boundary G x t Sᶜ = boundary G x t S := by
  simp only [boundary,edgeCut_compl]

theorem Designated.compl (h : Designated G x t A S) : Designated G x t A Sᶜ := by
  refine ⟨isNonTrivialCut_compl h.1,?_⟩
  simpa only [fixed,mass,boundary_compl,edgeCut_compl] using h.2

omit [Fintype F] in
theorem boundary_interval (hST : S ⊆ T) (hTU : T ⊆ U) :
    boundary G x t S ∩ boundary G x t U ⊆ boundary G x t T := by
  intro e he
  obtain ⟨heS,heU⟩ := mem_inter.mp he
  obtain ⟨hs,hm⟩ := mem_inter.mp heS
  obtain ⟨a,ha,b,_,hab⟩ := mem_edgeCut.mp hs
  have hc := (EvenCuts.mem_cut_of_eq hab).mp (mem_inter.mp heU).1
  have hb : b ∉ U := (hc.resolve_right fun h => h.2 (hTU (hST ha))).2
  exact mem_inter.mpr ⟨mem_edgeCut.mpr ⟨a,hST ha,b,mem_compl.mpr (mt (@hTU b) hb),hab⟩,hm⟩

noncomputable def shores (G : Network V F E) (x : E → ℝ) (t : ℝ) (A : Finset E)
    (r : V) : Finset (Finset V) := by
  classical
  exact univ.filter (fun S => Designated G x t A S ∧ r ∉ S)

@[simp] theorem mem_shores {r : V} :
    S ∈ shores G x t A r ↔ Designated G x t A S ∧ r ∉ S := by
  classical
  simp [shores]

theorem AtThree.laminar (h3 : AtThree G x t A) (r : V) :
    Laminar.IsLaminar (shores G x t A r) := by
  intro S hS T hT
  obtain ⟨hs,rs⟩ := mem_shores.mp hS
  obtain ⟨ht,rt⟩ := mem_shores.mp hT
  by_contra! h
  obtain ⟨v,hv,hv'⟩ := not_disjoint_iff.mp h.1
  obtain ⟨u,hu,hu'⟩ := not_subset.mp h.2.1
  obtain ⟨w,hw,hw'⟩ := not_subset.mp h.2.2
  exact hs.not_crossing ht h3
    ⟨⟨u,mem_sdiff.mpr ⟨hu,hu'⟩⟩,⟨v,mem_inter.mpr ⟨hv,hv'⟩⟩,
      ⟨w,mem_sdiff.mpr ⟨hw,hw'⟩⟩,⟨r,mem_compl.mpr fun h => (mem_union.mp h).elim rs rt⟩⟩

end MAP.Sparse
