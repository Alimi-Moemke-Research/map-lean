/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.CycleJoinPrice
public import MAP.CycleJoinMass
public import MAP.EightPairs
import MAP.JoinCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Choosing a minimum-price join for the short-cycle savings bounds

Apply the odd-cut dominant to the vector supported on the matching and
external positive labels. Subtract the matching price and divide by two.
The two choices of prices yield the comparisons for six and eight pairs.
-/

@[expose] public section
noncomputable section
namespace MAP.CycleJoin

open Finset Cslib.Multigraph

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq F] [DecidableEq E] (G : Network V F E) (z : E → ℝ)

theorem minimum_join (hp : ∀ v, (incidence G.free v).card = 1)
    (hz : ∀ e, 0 ≤ z e ∧ z e ≤ 2) (hb : G.CutBounds z)
    (w u : ℝ) (hw : 0 < w) (hu : 2 < w + u) :
    ∃ J : Finset (F ⊕ E), Join.IsJoin (ends G) univ J ∧ J.toRight ⊆ external G z ∧
      Minimal G z (price z w u) J ∧ Thin G J ∧ Fintype.card F ≤ J.card ∧
      (∑ k ∈ J, price z w u k) ≤ ∑ k, price z w u k * capacity G z k := by
  have he : (univ : Finset V).card % 2 = 0 := by
    rw [card_univ,perfect_card G hp]
    omega
  have hn := fun e => (hz e).1
  have hc := price_pos (F := F) z w u (fun e => (hz e).2) hw hu
  obtain ⟨J₀,hj,hs,hc₀⟩ := Join.cost (ends G) univ (capacity G z) (price z w u) he
    (capacity_nonneg G z hn) (capacity_safe G z hp hn hb) (fun i => (hc i).le)
  obtain ⟨J,hJ,hsub,hmin,hthin,hle⟩ :=
    minimize G z (price z w u) hc hj (supported G z hs)
  exact ⟨J,hJ,hsub,hmin,hthin,join_card G hp hJ,hle.trans hc₀⟩

/-- The comparison with costs 24/7 on free labels and 26/7 - z e on paid labels. -/
theorem six (hp : ∀ v, (incidence G.free v).card = 1)
    (hz : ∀ e, 0 ≤ z e ∧ z e ≤ 2) (hb : G.CutBounds z) :
    ∃ J : Finset (F ⊕ E), Join.IsJoin (ends G) univ J ∧ J.toRight ⊆ external G z ∧
      Minimal G z (price z (24/7) (2/7)) J ∧ Thin G J ∧ Fintype.card F ≤ J.card ∧
      CycleSavings.joinCharge (Fintype.card F - J.toLeft.card) (J.card - Fintype.card F)
        (∑ e ∈ J.toRight, z e) ≤
      8 / 7 * ((∑ e, z e) - Fintype.card F) + 2 * (∑ e ∈ external G z, z e) / 21 -
      (∑ e ∈ external G z, z e ^ 2) / 3 := by
  obtain ⟨J,hj,hs,hm,ht,hcard,hc⟩ :=
    minimum_join G z hp hz hb (24/7) (2/7) (by norm_num) (by norm_num)
  refine ⟨J,hj,hs,hm,ht,hcard,?_⟩
  unfold CycleSavings.joinCharge
  linarith only [compare G z (24/7) (2/7) (fun e => (hz e).1) J hcard hc]

/-- The comparison with costs 32/9 on free labels and 34/9 - z e on paid labels. -/
theorem eight (hp : ∀ v, (incidence G.free v).card = 1)
    (hz : ∀ e, 0 ≤ z e ∧ z e ≤ 2) (hb : G.CutBounds z) :
    ∃ J : Finset (F ⊕ E), Join.IsJoin (ends G) univ J ∧ J.toRight ⊆ external G z ∧
      Minimal G z (price z (32/9) (2/9)) J ∧ Thin G J ∧ Fintype.card F ≤ J.card ∧
      EightPairs.joinCharge (Fintype.card F - J.toLeft.card) (J.card - Fintype.card F)
        (∑ e ∈ J.toRight, z e) ≤
      32 / 27 * ((∑ e, z e) - Fintype.card F) + 2 * (∑ e ∈ external G z, z e) / 27 -
      (∑ e ∈ external G z, z e ^ 2) / 3 := by
  obtain ⟨J,hj,hs,hm,ht,hcard,hc⟩ :=
    minimum_join G z hp hz hb (32/9) (2/9) (by norm_num) (by norm_num)
  refine ⟨J,hj,hs,hm,ht,hcard,?_⟩
  unfold EightPairs.joinCharge
  linarith only [compare G z (32/9) (2/9) (fun e => (hz e).1) J hcard hc]

end MAP.CycleJoin
