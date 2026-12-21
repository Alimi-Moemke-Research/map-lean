/- SPDX-License-Identifier: Apache-2.0 -/
module

public import JainChosen
public import JainPinned

/-!
# Cost and feasibility of iterative rounding

The potential charges each unit coordinate once and each fractional
coordinate twice its current cost. At most one iteration per label is
needed. The implementation always executes the same number of iterations,
so the proof also covers steps from an already integral solution.
-/

@[expose] public section
namespace MAP.Backend.Face

open Finset MAP.BasicPoint MAP.TightRows MAP.JainProgress Cslib.Multigraph Cslib.WeightedCut

variable (I : Input) (h : Backend.Valid I) (k : ℕ) (c : Vec)
    (hc : c.length = I.2.2.length) (hnc : ∀ z ∈ c, 0 ≤ z)
include hc hnc

theorem roundStep_spec (p : Point) (hp : Allowed I h k p) :
    let q := roundStep ((I,k),c) p
    let x := decode I h p
    let z := decode I h q
    Allowed I h k q ∧ (∀ e, x e = 0 ∨ x e = 1 → z e = x e) ∧
    potential (prices I h c) z ≤ potential (prices I h c) x ∧
    ((fractional x).Nonempty → (fractional z).card < (fractional x).card) := by
  let v := pinned ((I,k),c) p
  obtain ⟨hv,hfix,hcost,hheavy⟩ := pinned_spec I h k c p hc hnc hp
  have he := decode_roundUp I h v hv.1 hv.2.1 hv.2.2.1
  dsimp only [roundStep,Allowed]
  rw [he]
  refine ⟨⟨?_,hv.2.1,bumped_box hv.2.2.1,bumped_safe hv.2.2.1 hv.2.2.2⟩,bumped_frozen hfix,
    potential_bumped (prices_nonneg I h c hc hnc) hcost hfix,
    fractional_lt hp.2.2.1 hfix hheavy⟩
  rw [roundUp,List.length_map]
  exact hv.1

private theorem iterate_round (n : ℕ) (p : Point) (hp : Allowed I h k p)
    (hlen : (fractional (decode I h p)).card ≤ n) :
    let q := (roundStep ((I,k),c))^[n] p
    let x := decode I h p
    let z := decode I h q
    Allowed I h k q ∧ (∀ e, x e = 0 ∨ x e = 1 → z e = x e) ∧
    potential (prices I h c) z ≤ potential (prices I h c) x ∧
    (∀ e, z e = 0 ∨ z e = 1) := by
  induction n generalizing p with
  | zero =>
    exact ⟨hp,fun _ _ => rfl,le_rfl,integral_of_empty hp.2.2.1
      (card_eq_zero.mp (Nat.eq_zero_of_le_zero hlen))⟩
  | succ n ih =>
    let q := roundStep ((I,k),c) p
    obtain ⟨hq,hfix,hcost,hdrop⟩ := roundStep_spec I h k c hc hnc p hp
    have hc' : (fractional (decode I h q)).card ≤ n := by
      by_cases hex : (fractional (decode I h p)).Nonempty
      · exact Nat.le_of_lt_succ (lt_of_lt_of_le (hdrop hex) hlen)
      · have hint := integral_of_empty hp.2.2.1 (not_nonempty_iff_eq_empty.mp hex)
        have he : decode I h q = decode I h p := funext fun e => hfix e (hint e)
        rw [he,not_nonempty_iff_eq_empty.mp hex,card_empty]
        exact Nat.zero_le _
    rw [Function.iterate_succ_apply]
    obtain ⟨hf,hfixed,hc'',hint⟩ := ih q hq hc'
    refine ⟨hf,fun e hx => ?_,hc''.trans hcost,hint⟩
    exact (hfixed e (by rw [hfix e hx]; exact hx)).trans (hfix e hx)

/-- The selected keys are distinct. Their support, cost, and cut
guarantees hold simultaneously, including when some prices vanish. -/
theorem jain_spec (p : Point) (hp : Allowed I h k p) :
    let ys := jain (((I,k),c),p)
    let Q := Backend.selection I.2.2 ys
    let x := decode I h p
    let G := network I h
    ys.Nodup ∧ (∀ a ∈ ys, a ∈ I.2.2.map Prod.fst) ∧ (∀ e ∈ Q, 0 < x e) ∧
    (∑ e ∈ Q, prices I h c e) ≤ 2 * ∑ e, prices I h c e * x e ∧
    ∀ S, IsNonTrivialCut S → k ≤ (edgeCut G.free S).card + (edgeCut G.paid S ∩ Q).card := by
  let q := integral ((I,k),c) p
  have hh : (fractional (decode I h p)).card ≤ p.1.length := by
    rw [hp.1]
    have he := Fintype.card_congr (indexEquiv I.2.2 h.2)
    rw [Fintype.card_fin] at he
    exact (card_le_univ _).trans he.ge
  obtain ⟨hq,hfix,hcost,hint⟩ := iterate_round I h k c hc hnc _ p hp hh
  obtain ⟨hn,hk,he⟩ := chosen_spec I h q hq.1 hq.2.1
  refine ⟨hn,hk,?_⟩
  change Backend.selection I.2.2 (jain (((I,k),c),p)) = MAP.JainProgress.selection (decode I h q) at he
  rw [he]
  refine ⟨?_,?_,selection_safe hint hq.2.2.2⟩
  · intro e he
    refine lt_of_le_of_ne (hp.2.2.1 e).1 fun hz => ?_
    have h1 : decode I h q e = 1 := MAP.JainProgress.mem_selection.mp he
    exact zero_ne_one (hz.trans ((hfix e (.inl hz.symm)).symm.trans h1))
  · change ∀ e, decode I h q e = 0 ∨ decode I h q e = 1 at hint
    rw [selection_cost _ hint]
    exact hcost.trans (potential_le _ (prices_nonneg I h c hc hnc))

end MAP.Backend.Face
