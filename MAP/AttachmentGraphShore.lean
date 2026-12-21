/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.AttachmentGraph
import MAP.EvenCuts
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Translating between indexed colors and finite shores

Every nontrivial shore is represented, and its indexed crossing term
for a label is precisely the contribution of the label in the network.
-/

@[expose] public section
namespace MAP.Attachment.Graph

open Expanded Finset Cslib.Multigraph Cslib.WeightedCut

variable {k : ℕ} {s : ℕ → Choice}

def paint (U : Leaves) (T : Colors) : Vertex k s → Bool
  | .inl i => U i.val
  | .inr (r,c) => T r.1.val r.2.val c

def shore (k : ℕ) (s : ℕ → Choice) (U : Leaves) (T : Colors) :=
  univ.filter (fun v : Vertex k s => paint U T v)

@[simp] theorem mem_shore (U : Leaves) (T : Colors) (v : Vertex k s) :
    v ∈ shore k s U T ↔ paint U T v = true := by simp [shore]

theorem represent (S : Finset (Vertex k s)) : ∃ U T, shore k s U T = S := by
  let U (i : ℕ) := if h : i < k+2 then decide ((leaf ⟨i,h⟩ : Vertex k s) ∈ S) else false
  let T (j : ℕ) (t c : Fin 3) := if h : j < k then
    if g : (choice s j).present t then decide (corner (k := k) (s := s) ⟨⟨j,h⟩,⟨t,g⟩⟩ c ∈ S)
    else false else false
  refine ⟨U,T,?_⟩
  ext v
  rcases v with i | ⟨⟨j,t⟩,c⟩
  · simp [paint,U,i.isLt,leaf]
  · simp [paint,T,j.isLt,t.property,corner]

theorem proper_iff (U : Leaves) (T : Colors) :
    Proper k s U T ↔ IsNonTrivialCut (shore k s U T) := by
  let a : Vertex k s := leaf 0
  have ha : a ∈ shore k s U T ↔ U 0 = true := mem_shore _ _ _
  constructor
  · intro h
    have hh : ∃ v : Vertex k s, paint U T v ≠ U 0 := by
      rcases h with ⟨i,hi,hn⟩ | ⟨j,hj,t,c,ht,hn⟩
      · exact ⟨leaf ⟨i,by omega⟩,hn⟩
      · exact ⟨corner ⟨⟨j,hj⟩,⟨t,ht⟩⟩ c,hn⟩
    obtain ⟨v,hv⟩ := hh
    have he : ¬ (v ∈ shore k s U T ↔ a ∈ shore k s U T) := by
      rw [ha,mem_shore]
      exact fun he => hv (Bool.eq_iff_iff.mpr he)
    constructor
    · by_cases hh : a ∈ shore k s U T
      · exact ⟨a,hh⟩
      · exact ⟨v,of_not_not fun hn => he (iff_of_false hn hh)⟩
    · intro heq
      simp [heq] at he
  intro h
  by_contra hn
  have he (v : Vertex k s) : paint U T v = U 0 := by
    rcases v with i | ⟨⟨j,t⟩,c⟩
    · exact of_not_not fun h => hn (.inl ⟨i,by omega,h⟩)
    · exact of_not_not fun h => hn (.inr ⟨j,j.isLt,t,c,t.property,h⟩)
  obtain ⟨v,hv⟩ := h.1
  apply h.2
  exact eq_univ_of_forall fun x => (mem_shore U T x).mpr
    ((he x).trans ((he v).symm.trans ((mem_shore U T v).mp hv)))

variable {I : Type} [Fintype I] [DecidableEq I]

noncomputable def contribution (p : I → Sym2 (Vertex k s)) (x : I → ℝ)
    (U : Leaves) (T : Colors) (i : I) :=
  if i ∈ edgeCut p (shore k s U T) then x i else 0

theorem crossing (p : I → Sym2 (Vertex k s)) (x : I → ℝ)
    (U : Leaves) (T : Colors) (i : I) {a b : Vertex k s} (h : p i = s(a,b)) :
    contribution p x U T i = val (x i) (paint U T a) (paint U T b) := by
  simp only [contribution,EvenCuts.mem_cut_of_eq h,mem_shore,Expanded.val,bit]
  cases paint U T a <;> cases paint U T b <;> simp

theorem crossing_sum (p : I → Sym2 (Vertex k s)) (x : I → ℝ) (U : Leaves) (T : Colors) :
    (∑ i ∈ edgeCut p (shore k s U T), x i) = ∑ i, contribution p x U T i := by
  unfold contribution
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]

end MAP.Attachment.Graph
