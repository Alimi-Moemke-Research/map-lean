/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.SparseBound

/-!
# Theorem D.1 for sequences of labelled instances

The vertex and label sets may change with the index. The vector
need only be feasible. At every index the comparison is with the
actual integral optimum.
-/

@[expose] public section
noncomputable section
namespace MAP.Sparse

open Finset Filter Topology

structure Sample where
  V : Type
  F : Type
  E : Type
  [fv : Fintype V]
  [ff : Fintype F]
  [fe : Fintype E]
  [dv : DecidableEq V]
  [df : DecidableEq F]
  [de : DecidableEq E]
  G : Network V F E
  x : E → ℝ
  valid : G.IsInstance
  feasible : G.LPFeasible x

attribute [local instance] Sample.fv Sample.ff Sample.fe Sample.dv Sample.df Sample.de

namespace Sample

variable (s : Sample)

def value : ℝ := ∑ e, s.x e
def slack : ℝ := excess s.G s.x
def branching : ℝ := P s.G s.x

def solutions : Finset (Finset s.E) := by
  classical
  exact univ.filter s.G.Feasible

theorem mem_solutions (Q : Finset s.E) : Q ∈ s.solutions ↔ s.G.Feasible Q := by
  classical
  simp [solutions]

theorem nonempty : s.solutions.Nonempty := ⟨univ,(s.mem_solutions _).mpr s.valid.2.2⟩

def optimum : ℝ := (s.solutions.image Finset.card).min' (s.nonempty.image _)

theorem optimum_attained : ∃ Q, s.G.Feasible Q ∧ s.optimum = Q.card := by
  obtain ⟨Q,hQ,hc⟩ := mem_image.mp (min'_mem _ (s.nonempty.image Finset.card))
  exact ⟨Q,(s.mem_solutions Q).mp hQ,congrArg Nat.cast hc.symm⟩

theorem optimum_le (Q : Finset s.E) (hQ : s.G.Feasible Q) : s.optimum ≤ Q.card :=
  Nat.cast_le.mpr (min'_le _ _ (mem_image_of_mem Finset.card ((s.mem_solutions Q).mpr hQ)))

theorem value_pos : 0 < s.value := (lp_bounds s.valid s.feasible).1

theorem slack_nonneg : 0 ≤ s.slack := (lp_bounds s.valid s.feasible).2.2.1

theorem estimate (n : ℕ) (hn : 0 < n) :
    s.optimum ≤ 13 / 9 * s.value + s.branching + 32 * s.value / n +
      10 * 2 ^ (n + 2) * s.slack := by
  obtain ⟨Q,hQ,hb⟩ := finite_bound s.valid s.feasible hn
  exact (s.optimum_le Q hQ).trans hb

end Sample

/-- Theorem D.1. The error divided by the LP value tends to zero. -/
theorem sparse_support (s : ℕ → Sample)
    (ht : Tendsto (fun i => (s i).slack / (s i).value) atTop (𝓝 0)) :
    ∃ err : ℕ → ℝ, Tendsto (fun i => err i / (s i).value) atTop (𝓝 0) ∧
      ∀ i, (s i).optimum ≤ 13 / 9 * (s i).value + (s i).branching + err i :=
  limit_bound (fun i => (s i).value_pos) (fun i => (s i).slack_nonneg) ht
    (fun i => (s i).estimate)

theorem branching_lower (s : ℕ → Sample)
    (ht : Tendsto (fun i => (s i).slack / (s i).value) atTop (𝓝 0))
    (hi : Tendsto (fun i => (s i).optimum / (s i).value) atTop (𝓝 (3 / 2)))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, 1 / 18 - ε ≤ (s i).branching / (s i).value :=
  eventually_branching (fun i => (s i).value_pos) (fun i => (s i).slack_nonneg) ht
    (fun i => (s i).estimate) hi ε hε

end MAP.Sparse
