/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.CycleAlternating
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset

/-!
# Packing short alternating cycles in the original support

A cycle is specified by its vertex set and paid matching. Connectivity
and degree one in each matching force alternation. We count pairs by
halving the vertex count and require at least two pairs.
-/

@[expose] public section
noncomputable section
namespace MAP.CycleJoin

open Finset Cslib.Multigraph

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq F] [DecidableEq E]
    (G : Network V F E) (x : E → ℝ) (k : ℕ)

def IsPacking (U : Finset (Finset V)) : Prop :=
  (∀ D ∈ U, ∀ R ∈ U, D ≠ R → Disjoint D R) ∧
  ∀ D ∈ U, 4 ≤ D.card ∧ D.card ≤ 2 * k ∧ ∃ P, Alternating G x D P

def families : Finset (Finset (Finset V)) := by
  classical
  exact univ.filter (IsPacking G x k)

def packing : ℕ := (families G x k).sup Finset.card

omit [DecidableEq F] in
theorem attains_packing : ∃ U, IsPacking G x k U ∧ U.card = packing G x k := by
  classical
  have hn : (families G x k).Nonempty := ⟨∅,by simp [families,IsPacking]⟩
  obtain ⟨U,hu,hmax⟩ := exists_max_image _ card hn
  exact ⟨U,(mem_filter.mp hu).2,le_antisymm (le_sup (f := card) hu) (Finset.sup_le hmax)⟩

omit [DecidableEq F] in
theorem packing_ge (U : Finset (Finset V)) (hu : IsPacking G x k U) :
    U.card ≤ packing G x k := by
  classical
  exact le_sup (f := card) (show U ∈ families G x k from mem_filter.mpr ⟨mem_univ _,hu⟩)

theorem from_join (J : Finset (F ⊕ E)) (hp : ∀ v, (incidence G.free v).card = 1)
    (hj : Join.IsJoin (ends G) univ J) (hs : J.toRight ⊆ external G x) :
    ((active G J).filter (fun i => surplus G J (vertices G J i) = 0 ∧
      omitted G J (vertices G J i) ≤ k)).card ≤ packing G x k := by
  let S := (active G J).filter (fun i => surplus G J (vertices G J i) = 0 ∧
    omitted G J (vertices G J i) ≤ k)
  have hinj : Function.Injective (vertices G J) := by
    intro i j he
    by_contra hn
    obtain ⟨v,hv⟩ := (piece G J i).ne
    exact disjoint_left.mp (vertices_disjoint G J hn) hv (he ▸ hv)
  change S.card ≤ _
  rw [← card_image_of_injective S hinj]
  apply packing_ge
  constructor
  · intro A ha B hb h
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    exact vertices_disjoint G J (fun he => h (congrArg _ he))
  · intro A ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨hm,hd,hk⟩ := mem_filter.mp hi
    have hc := piece G J i
    obtain ⟨ha,hzero,hlo⟩ := alternating G J _ x hp hj hs hc (mem_filter.mp hm).2 hd
    have hn := hc.count G J _ hp
    unfold omitted at hk hlo
    exact ⟨by omega,by omega,_,ha⟩

end MAP.CycleJoin
