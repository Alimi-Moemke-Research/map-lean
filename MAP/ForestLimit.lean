/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.ForestBound
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Forest solutions uniform in the comparison vector

A minimum-cardinality purchase satisfies both estimates simultaneously.
The final statement expresses the asymptotic consequence of Theorem E.2
for a sequence of instances whose vertex and label sets may vary.
-/

@[expose] public section
noncomputable section
namespace MAP.Forest

open Finset Filter Topology

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq E] {G : Network V F E}

theorem IsForest.both_bounds (h : IsForest G) (n : 2 ≤ Fintype.card V)
    (hf : G.Feasible univ) :
    ∃ Q, G.Feasible Q ∧ ∀ x, G.LPFeasible x →
      (Q.card : ℝ) ≤ costBound (∑ e, x e) (parts G).card ∧
      ((∑ e, x e) < ((parts G).card : ℝ) + 1/2 → Q.card ≤ (3 * (parts G).card - 1) / 2) := by
  classical
  let L := univ.filter G.Feasible
  have hn : L.Nonempty := ⟨univ,mem_filter.mpr ⟨mem_univ _,hf⟩⟩
  obtain ⟨Q,hq,hmin⟩ := L.exists_min_image card hn
  have hm (P) (hp : G.Feasible P) := hmin P (mem_filter.mpr ⟨mem_univ _,hp⟩)
  refine ⟨Q,(mem_filter.mp hq).2,fun x hx => ⟨?_,?_⟩⟩
  · obtain ⟨P,hP,hc⟩ := h.sublinear_bound n hx
    exact (Nat.cast_le.mpr (hm P hP)).trans hc
  · intro ht
    obtain ⟨P,hP,hc⟩ := h.floor_below_half n hx ht
    exact (hm P hP).trans hc

structure Sample where
  V : Type
  F : Type
  E : Type
  [fv : Fintype V]
  [ff : Fintype F]
  [fe : Fintype E]
  [dv : DecidableEq V]
  [de : DecidableEq E]
  G : Network V F E
  x : E → ℝ
  size : 2 ≤ Fintype.card V
  forest : IsForest G
  feasible : G.LPFeasible x

attribute [local instance] Sample.fv Sample.ff Sample.fe Sample.dv Sample.de

def Sample.value (s : Sample) := ∑ e, s.x e
def Sample.relative (s : Sample) := (s.value - (parts s.G).card) / s.value

def errorRatio (t : ℝ) := 3 * √((3 + t) * t) + 9 / 2 * t

theorem Sample.normalized (s : Sample) :
    costBound s.value (parts s.G).card = (3 / 2 + errorRatio s.relative) * s.value := by
  have hk : 0 < (parts s.G).card := by
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp (by have := s.size; omega : 0 < Fintype.card s.V)
    obtain ⟨K,hK,_⟩ := part_exists s.G v
    exact card_pos.mpr ⟨K,hK⟩
  have hv : 0 < s.value := (Nat.cast_pos.mpr hk).trans_le (s.forest.lower s.size s.feasible)
  have he : s.relative * s.value = s.value - (parts s.G).card := div_mul_cancel₀ _ hv.ne'
  have ht : (3 * s.value + (s.value - (parts s.G).card)) * (s.value - (parts s.G).card) =
      s.value ^ 2 * ((3 + s.relative) * s.relative) := by
    rw [← he]
    ring
  unfold costBound errorRatio
  rw [ht,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hv.le,← he]
  ring

theorem sublinear_excess (s : ℕ → Sample)
    (h : Tendsto (fun i => (s i).relative) atTop (𝓝 0)) :
    ∃ (Q : (i : ℕ) → Finset (s i).E) (err : ℕ → ℝ), Tendsto err atTop (𝓝 0) ∧
      ∀ i, (s i).G.Feasible (Q i) ∧
        ((Q i).card : ℝ) ≤ (3 / 2 + err i) * (s i).value := by
  choose Q hQ hb using fun i => (s i).forest.sublinear_bound (s i).size (s i).feasible
  refine ⟨Q,fun i => errorRatio (s i).relative,?_,fun i => ⟨hQ i,?_⟩⟩
  · have hc : Continuous errorRatio := by
      unfold errorRatio
      fun_prop
    simpa [Function.comp_def,errorRatio] using (hc.tendsto 0).comp h
  · rw [← (s i).normalized]
    exact hb i

end MAP.Forest
