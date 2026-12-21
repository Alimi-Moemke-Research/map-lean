/- SPDX-License-Identifier: Apache-2.0 -/
module

public import JainCorrect
public import JainTime

/-!
# Polynomial-time factor-two rounding for a common integral demand

The input contains the graph, binary demand, nonnegative integer prices,
and a feasible boxed point with a common denominator. Mandatory labels
are arbitrary. Optional labels of weight zero are never purchased.
-/

@[expose] public section
namespace MAP.Backend.Face

open Finset Cslib.Multigraph Cslib.WeightedCut Turing.MultiTapeTM

theorem jain_polytime :
    ComputableInPolyTime jain (encProd encJob encPoint) encNames ∧
    ∀ (I : Input) (h : Backend.Valid I) (k : ℕ) (c : Vec) (p : Point),
    c.length = I.2.2.length → (∀ z ∈ c, 0 ≤ z) → Allowed I h k p →
    let ys := jain (((I,k),c),p)
    let Q := Backend.selection I.2.2 ys
    let x := decode I h p
    let G := network I h
    ys.Nodup ∧ (∀ a ∈ ys, a ∈ I.2.2.map Prod.fst) ∧ (∀ e ∈ Q, 0 < x e) ∧
    (∑ e ∈ Q, prices I h c e) ≤ 2 * ∑ e, prices I h c e * x e ∧
    ∀ S, IsNonTrivialCut S → k ≤ (edgeCut G.free S).card + (edgeCut G.paid S ∩ Q).card :=
  ⟨jain_time,fun I h k c p hc hnc => jain_spec I h k c hc hnc p⟩

end MAP.Backend.Face
