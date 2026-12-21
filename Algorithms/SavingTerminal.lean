/- SPDX-License-Identifier: Apache-2.0 -/
module

public import RootSolver
public import PieceBackend

/-!
# Detecting and solving the terminal case of the savings algorithm

At a root with a factor-critical endpoint graph, the flexibility loop
raises no flags. Only the root itself may need a repair. The cost estimate
uses the cut lower bounds and nonnegativity without an upper box constraint.
-/

@[expose] public section
namespace MAP.Backend.Saving

open Finset MAP.Endpoint MAP.Matching
open Cslib.Combinatorics.HamiltonianAndGallai
open Cslib.Complexity Turing.MultiTapeTM

set_option synthInstance.maxSize 512

def terminal (I : Input) (root : ℕ) : List ℕ := atRoot I root

def done (I : Input) (root : ℕ) : Bool := criticalTest (endpointGraph I [root] [])

@[fun_prop] theorem terminal_polytime :
    ComputableInPolyTime (fun z : Input × ℕ => terminal z.1 z.2)
      (encProd encInput encNat) encNames :=
  atRoot_polytime

@[fun_prop] theorem done_polytime :
    ComputableInPolyTime (fun z : Input × ℕ => done z.1 z.2)
      (encProd encInput encNat) encBool := by
  have h : ComputableInPolyTime (fun z : Input × ℕ => ((z.1,[z.2]), ([] : List ℕ)))
      (encProd encInput encNat) encEndpointInput := by fun_prop
  exact criticalTest_polytime.comp (endpointGraph_polytime.comp h)

theorem terminal_sublist (I : Input) (root : ℕ) :
    (terminal I root).Sublist (I.2.2.map Prod.fst) :=
  repairAll_sublist I _ _ root

/-- With a near-perfect matching, the maximum matchings missing each
individual vertex already certify factor-criticality. No connectivity
assumption is needed for this test. -/
theorem criticalTest_near (G : Cslib.Complexity.Graph) {M : Finset (Sym2 {i // i ∈ G.vertices})}
    (hM : IsEdgeMatching G.induced M)
    (hone : 2 * M.card + 1 = Fintype.card {i // i ∈ G.vertices}) :
    criticalTest G = true ↔ IsFactorCritical G.induced := by
  rw [criticalTest,decide_eq_true_eq,List.length_eq_zero_iff,factorCritical_iff]
  constructor
  · intro h
    refine ⟨Fintype.card_pos_iff.mp (by omega),?_⟩
    intro v
    have hex : v ∈ gallaiD G.induced := by
      by_contra hv
      have := (mem_forcedNames G v).mpr hv
      simp [h] at this
    obtain ⟨N,hN,hv⟩ := (mem_gallaiD_iff G.induced v).mp hex
    refine ⟨N,hN.1,eq_of_subset_of_card_le (subset_erase.mpr ⟨subset_univ _,hv⟩) ?_⟩
    rw [matchedFinset_card_eq_two_mul hN.1,hN.2,← (near_perfect_edge_max hM hone).2,
      card_erase_of_mem (mem_univ _),card_univ]
    omega
  · rintro ⟨_,h⟩
    by_contra hn
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ hn
    let v : {i // i ∈ G.vertices} :=
      ⟨i,Graph.mem_distinctVertices.mp (List.mem_filter.mp hi).1⟩
    obtain ⟨N,hN,hcov⟩ := h v
    have hcard := card_erase_add_one (mem_univ v)
    rw [← hcov,matchedFinset_card_eq_two_mul hN,card_univ] at hcard
    exact (mem_forcedNames G v).mp hi ((mem_gallaiD_iff G.induced v).mpr
      ⟨N,near_perfect_edge_max hN hcard,by rw [hcov]; exact notMem_erase _ _⟩)

variable (I : Input) (h : Valid I)

theorem criticalTest_endpoint (A : List ℕ) (hm : (network I h).FreeMatching) :
    criticalTest (endpointGraph I A []) = true ↔
      IsFactorCritical (graph (network I h) (decodeBlocks I A h) hm (rowOrientation I h hm) ∅) := by
  have he : selection I.2.1 [] = ∅ := by ext; simp
  rw [endpointGraph_spec I A [] h,he]
  have hcrit := criticalTest_near
    (Cslib.Complexity.Graph.mk (endpointNames I A) (endpointEdges I A ∅))
    (endpointMatching_ok I A h hm ∅) (endpointMatching_card I A h hm)
  rw [hcrit]
  let e := endpointEquiv I A h hm
  let G := graph (network I h) (decodeBlocks I A h) hm (rowOrientation I h hm) ∅
  let H := endpointFamily I A ∅
  have adj : ∀ p q, G.Adj p q ↔ H.Adj (e p) (e q) :=
    fun p q => (endpointEdges_adj I A h hm ∅ p q).symm
  have rev : ∀ p q, H.Adj p q ↔ G.Adj (e.symm p) (e.symm q) := by
    intro p q
    rw [adj,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  exact ⟨Renumber.critical _ rev,Renumber.critical _ adj⟩

theorem done_iff (hm : (network I h).FreeMatching) (r : (network I h).Block) :
    done I (representative I h r).val = true ↔
      IsFactorCritical (graph (network I h) {r} hm (rowOrientation I h hm) ∅) := by
  rw [done,criticalTest_endpoint I h _ hm,decodeBlocks_singleton I h hm r]

/-- At a terminal root, the extra copies in the block expansion can be
charged to a nonnegative vector satisfying the cut inequalities. -/
theorem terminal_spec (hi : (network I h).IsInstance) (r : (network I h).Block)
    (x : Entry I.2.2 → ℝ) (h0 : ∀ e, 0 ≤ x e) (hx : (network I h).CutBounds x)
    (hc : IsFactorCritical (graph (network I h) {r} hi.2.1 (rowOrientation I h hi.2.1) ∅)) :
    let y := selection I.2.2 (terminal I (representative I h r).val)
    (network I h).Feasible y ∧
      2 * (y.card : ℝ) ≤ 2 * (Fintype.card (network I h).Block : ℝ) + (∑ e, x e) := by
  obtain ⟨hf,hcost⟩ := atRoot_cost_nonneg I h hi r x h0 hx
  have hr := repairSet_card I (rootFlags I h r) (representative I h r).val h hi.2.1
  rw [rootFlags_empty I h hi r hc,card_empty,add_zero] at hr
  unfold rootFlags at hr
  let y := selection I.2.2 (terminal I (representative I h r).val)
  have hc' : 2 * y.card ≤ 2 * Fintype.card (network I h).Block + ⌊∑ e, x e⌋₊ := by
    unfold y terminal
    omega
  have hcast : 2 * (y.card : ℝ) ≤ 2 * (Fintype.card (network I h).Block : ℝ) +
      (⌊∑ e, x e⌋₊ : ℝ) := by exact_mod_cast hc'
  exact ⟨hf,hcast.trans (add_le_add_right (Nat.floor_le (sum_nonneg fun e _ => h0 e)) _)⟩

end MAP.Backend.Saving
