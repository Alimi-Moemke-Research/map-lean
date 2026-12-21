/- SPDX-License-Identifier: Apache-2.0 -/
module

public import StrictSolver
public import MAP.NearSequence
import MAP.Contraction
import Mathlib.Tactic.Linarith

/-!
# Strict augmentation on arbitrary finite networks

Transport the purchases and the LP comparison along a faithful
numbering. The resulting label set works for all feasible vectors at
once. The integer inequality also gives a uniform additive saving of
one half for the optimum of each sample.
-/

@[expose] public section
namespace MAP.Backend

open Finset MAP.Contraction Cslib.Multigraph Cslib.WeightedCut

private theorem cut_key {V W L K : Type} [Fintype V] [Fintype W] [Fintype L] [Fintype K]
    [DecidableEq V] [DecidableEq W] (v : V ≃ W) (l : L ≃ K)
    {src : L → Sym2 V} {dst : K → Sym2 W}
    (h : ∀ a, dst (l a) = (src a).map v) (T : Finset W) (i : L) :
    i ∈ edgeCut src (lift v T) ↔ l i ∈ edgeCut dst T := by
  rw [mem_cut_lift,mem_edgeCut,mem_edgeCut,h]
  rfl

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Network V F E} {I : Input} {h : Valid I}
    (v : V ≃ Vtx I) (f : F ≃ Entry I.2.1) (e : E ≃ Entry I.2.2)
    (hf : ∀ a, (network I h).free (f a) = (G.free a).map v)
    (he : ∀ a, (network I h).paid (e a) = (G.paid a).map v)

include hf he in
theorem decode_feasible {P : Finset (Entry I.2.2)} (hp : (network I h).Feasible P) :
    G.Feasible (P.map e.symm.toEmbedding) := by
  intro S hs
  let T := lift v.symm S
  have hback : lift v T = S := by
    ext a
    simp [T]
  have hc : (edgeCut G.paid (lift v T) ∩ P.map e.symm.toEmbedding).card =
      (edgeCut (network I h).paid T ∩ P).card := by
    refine card_equiv e ?_
    intro a
    rw [mem_inter,mem_inter,cut_key v e he,mem_map_equiv,Equiv.symm_symm]
  rw [← hback,card_equiv f (cut_key v f hf T),hc]
  exact hp T (nontrivial_lift v.symm v.symm.surjective hs)

omit [DecidableEq E] in
include hf he in
theorem encode_lpFeasible {x : E → ℝ} (hx : G.LPFeasible x) :
    (network I h).LPFeasible (fun i => x (e.symm i)) := by
  refine ⟨fun _ => hx.1 _,?_⟩
  intro T ht
  have hc := hx.2 _ (nontrivial_lift v v.surjective ht)
  have heq : (∑ a ∈ edgeCut G.paid (lift v T), x a) =
      ∑ i ∈ edgeCut (network I h).paid T, x (e.symm i) :=
    sum_equiv e (cut_key v e he T) (fun _ _ => by simp)
  rwa [card_equiv f (cut_key v f hf T),heq] at hc

include hf he in
/-- Under any faithful numbering, the decoded output is feasible and
satisfies the strict integer bound against every feasible LP vector. -/
theorem solveStrict_decode (hg : G.IsInstance) :
    let Q := (selection I.2.2 (solveStrict I)).map e.symm.toEmbedding
    G.Feasible Q ∧ ∀ x : E → ℝ, G.LPFeasible x → 2 * Q.card + 1 ≤ 3 * ⌊∑ a, x a⌋₊ := by
  have hi := network_instance v f e hf he hg
  obtain ⟨hn,hk,hout,_⟩ := strict_polytime.2 I h hi
  refine ⟨decode_feasible v f e hf he hout,?_⟩
  intro x hx
  have hx' := encode_lpFeasible v f e hf he hx
  obtain ⟨z,hz,hfeas,hcost⟩ := strictCandidates_spec I h hi _ hx'
  have hmin := (bestSolution_spec I h (strictCandidates I) ⟨z,hz,hfeas⟩).2.2.2 z hz hfeas
  rw [Equiv.sum_comp e.symm x] at hcost
  rw [card_map,selection_card h.2 hn hk]
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hmin) 1).trans hcost

/-- The selected set of original labels is independent of the LP vector. -/
theorem strict_exists (hg : G.IsInstance) :
    ∃ Q : Finset E, G.Feasible Q ∧
      ∀ x : E → ℝ, G.LPFeasible x → 2 * Q.card + 1 ≤ 3 * ⌊∑ a, x a⌋₊ := by
  obtain ⟨I,h,v,f,e,hf,he⟩ := network_representable G
  exact ⟨_,solveStrict_decode v f e hf he hg⟩

/-- The nested floor form of the strict bound for arbitrary finite networks. -/
theorem strict_bound (hg : G.IsInstance) :
    ∃ Q : Finset E, G.Feasible Q ∧
      ∀ x : E → ℝ, G.LPFeasible x → Q.card ≤ (3 * ⌊∑ a, x a⌋₊ - 1) / 2 := by
  obtain ⟨Q,hQ,hcost⟩ := strict_exists hg
  refine ⟨Q,hQ,fun x hx => ?_⟩
  have := hcost x hx
  omega

open MAP.Sparse

attribute [local instance] Sample.fv Sample.ff Sample.fe Sample.dv Sample.df Sample.de

/-- Each sample saves at least one half compared with three halves of
the value of its feasible LP vector. -/
theorem sample_strict (s : Sample) : 2 * s.optimum + 1 ≤ 3 * s.value := by
  obtain ⟨Q,hQ,hcost⟩ := strict_exists s.valid
  have hc : 2 * (Q.card : ℝ) + 1 ≤ 3 * (⌊s.value⌋₊ : ℝ) := by
    exact_mod_cast hcost s.x s.feasible
  linarith only [s.optimum_le Q hQ,hc,Nat.floor_le s.value_pos.le]

open Filter Topology

/-- The sequence implications of Corollary C.1, including divergence. -/
theorem near_sequence (s : ℕ → Sample)
    (hi : Tendsto (fun i => (s i).optimum / (s i).value) atTop (𝓝 (3 / 2))) :
    Tendsto (fun i => (s i).value) atTop atTop ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      1 / 8 - ε ≤ (Near.D (s i).x - Near.B (s i).x) / (s i).value ∧
      1 / 2 - ε ≤
        ((univ.filter fun e => 0 < (s i).x e ∧ (s i).x e < 1 / 2).card : ℝ) / (s i).value :=
  Near.necessary_sequence s hi (fun i => sample_strict (s i))

end MAP.Backend
