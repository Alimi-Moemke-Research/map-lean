/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.AttachmentGraphPaid
public import MAP.AttachmentGraphFree
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Attaching incoming links at arbitrary corners in the Network model

The proof translates every network LP solution to indexed weights and
reconstructs the binary purchase on the original labels.
-/

@[expose] public section
namespace MAP.Attachment.Graph

open Expanded Finset Cslib.Multigraph Cslib.WeightedCut

variable {k : ℕ} {s : ℕ → Choice} (f g : ℕ → ℝ) (v : Fin 3 → ℝ) (x : ℕ → Table)

theorem graph_cut (U : Leaves) (T : Colors) :
    ((edgeCut free (shore k s U T)).card : ℝ) +
    (∑ e ∈ edgeCut paid (shore k s U T), pack f g v x e) = cut k s f g v x U T := by
  rw [free_cut,pack_cut,cut]
  simp only [sum_add_distrib]
  ring

theorem bounds_iff :
    (network k s).CutBounds (pack f g v x) ↔ Bounds k s f g v x := by
  constructor
  · intro hb U T hp
    rw [← graph_cut]
    exact hb _ ((proper_iff U T).mp hp)
  · intro hb S hs
    obtain ⟨U,T,rfl⟩ := represent S
    change 2 ≤ ((edgeCut free (shore k s U T)).card : ℝ) +
      (∑ e ∈ edgeCut paid (shore k s U T), pack f g v x e)
    rw [graph_cut]
    exact hb U T ((proper_iff U T).mpr hs)

theorem feasible (hg : g k = 0)
    (hy : (network k s).LPFeasible (pack f g v x)) : Feasible k s f g v x := by
  refine ⟨(bounds_iff f g v x).mp hy.2,hg,?_⟩
  intro j hj t ht c
  exact (hy.1 (.inr (.inr (⟨⟨j,hj⟩,⟨t,ht⟩⟩,c)))).1

theorem pack_binary (hb : Binary f g v x) (e : Paid k s) :
    pack f g v x e = 0 ∨ pack f g v x e = 1 := by
  rcases hb with ⟨hf,hg,hv,hx⟩
  rcases e with i | i | ⟨r,c⟩
  · exact hf i
  · exact hg i
  · rw [pack,weights]
    split
    · exact hv c
    · exact hx _ _ _

theorem purchase (hk : 2 ≤ k) (s : ℕ → Choice) :
    ∃ P : Finset (Paid k s), (network k s).Feasible P ∧ P.card = count k s := by
  obtain ⟨f,g,v,x,hb,hf,hc,_⟩ := Expanded.full hk s
  let y : Paid k s → ℝ := pack f g v x
  have he (e) : y e = 0 ∨ y e = 1 := pack_binary f g v x hb e
  have hy : (network k s).LPFeasible y := by
    refine ⟨?_,(bounds_iff f g v x).mpr hf.1⟩
    intro e
    rcases he e with h|h <;> rw [h] <;> norm_num
  refine ⟨_,(network k s).support_feasible hy,?_⟩
  have hs : ((univ.filter (fun e => 0 < y e)).card : ℝ) = ∑ e, y e := by
    rw [← sum_boole]
    apply sum_congr rfl
    intro e _
    rcases he e with h|h <;> simp [h]
  rw [show (∑ e, y e) = count k s from (pack_cost f g v x hk hf.2.1).trans hc] at hs
  exact_mod_cast hs

/-- An upper bound on the gap against every network LP solution.
The bound is strict when some endpoint is moved away from the outer
arm corners. -/
theorem full (hk : 2 ≤ k) (s : ℕ → Choice) :
    ∃ P : Finset (Paid k s), (network k s).Feasible P ∧ P.card = count k s ∧
    ∀ y, (network k s).LPFeasible y →
      0 < (∑ e, y e) ∧ (P.card : ℝ) / (∑ e, y e) ≤ MAP.Lower.ratio k ∧
      ((H k s ∪ W k s).Nonempty → (P.card : ℝ) / (∑ e, y e) < MAP.Lower.ratio k) := by
  obtain ⟨P,hP,hc⟩ := purchase hk s
  refine ⟨P,hP,hc,?_⟩
  intro y hy
  obtain ⟨f,g,v,x,rfl,hg⟩ := unpack y
  rw [hc,pack_cost f g v x hk hg]
  exact comparison hk (feasible f g v x hg hy)

end MAP.Attachment.Graph
