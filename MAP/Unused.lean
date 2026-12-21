/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.EndpointCharge
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Unused charges in Appendix B

A future separator can meet only genuine pairs with an unexposed endpoint.
We account for the original vertices and labels that are still eligible.
-/

@[expose] public section
noncomputable section
namespace MAP.Endpoint

open Finset MAP.Separator MAP.Matching MAP.Flexibility
open Cslib.Combinatorics.HamiltonianAndGallai
open Cslib.Multigraph Cslib.WeightedCut

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq F] [DecidableEq E]
    (G : Network V F E) (A : Finset G.Block) (hm : G.FreeMatching)
    (o : Orientation G) (x : E → ℝ)

def eligible (S : Finset F) : Finset V :=
  univ.filter fun v => (∃ f, v ∈ G.free f) ∧
    project G A hm o v ∉ gallaiD (graph G A hm o S)

def remaining (S : Finset F) : ℝ :=
  ∑ v ∈ eligible G A hm o S, G.excess x v

def candidates (S : Finset F) : Finset E :=
  univ.filter fun e => 0 < x e ∧ ∃ v ∈ eligible G A hm o S, v ∈ G.paid e

variable {x} {S : Finset F} {D : Finset (Finset (Point G A))} {B : Finset (Point G A)}

omit [DecidableEq E] in
/-- The selected separator pays for one new flexibility flag. Every
confined component contains the mate of one charged vertex, so its
cut lifts even though the projection can miss artificial endpoints. -/
theorem charge_unboxed (ha : A.Nonempty) (h0 : ∀ e, 0 ≤ x e) (hx : G.CutBounds x)
    (hc : ChargeSet (graph G A hm o S) (matching G A) none D B) :
    2 ≤ ∑ p ∈ B, weight G A hm o x p := by
  have hg (p : Point G A) (hp : p ∈ B) : ¬ flexible G ∅ (tag G A p) :=
    genuine_of_inflexible G A (separator_inflexible G A hm o (hc.separator hp))
  refine hc.charge_free_paid _ x _ (project_free G A hm o S) (project_paid G A hm o S)
    h0 ?_ ?_ _ (fun p hp => (degree_eq G A hm o x (hg p hp)).le)
  · intro K hK
    obtain ⟨f,hf⟩ := hc.assignment
    obtain ⟨p,hp⟩ := f.surjective ⟨K,hK⟩
    obtain ⟨q,hq,he⟩ := hf p
    rw [hp] at hq
    refine projected_bound G A hm o ha hx (hc.avoids K (mem_filter.mp hK).1) hq ?_
    rw [← matching_tag G A he]
    exact hg _ p.property
  · obtain ⟨p,hp⟩ := hc.minimal.nonempty
    exact projected_bound G A hm o ha hx (hc.root_outside (matching_misses_root G A))
      (mem_union_left _ hp) (hg _ hp)

omit [DecidableEq E] [Fintype V] [Fintype E] in
theorem paired_of_genuine {v : V} (h : ¬ flexible G ∅ (tag G A (project G A hm o v))) :
    ∃ f, v ∈ G.free f := by
  rw [tag_project] at h
  split at h
  · exact (h trivial).elim
  cases he : G.blockOf hm v with
  | inl f => exact ⟨f,(G.blockOf_eq_pair hm).mp he⟩
  | inr w => rw [he] at h; exact (h trivial).elim

omit [DecidableEq E] in
theorem remaining_nonneg (hV : 2 ≤ Fintype.card V) (hx : G.CutBounds x) :
    0 ≤ remaining G A hm o x S :=
  sum_nonneg fun v _ => G.excess_nonneg hV hx v

omit [DecidableEq E] in
theorem remaining_le (hV : 2 ≤ Fintype.card V) (hx : G.CutBounds x) :
    remaining G A hm o x S ≤ 2 * ((∑ e, x e) - (Fintype.card G.Block : ℝ)) := by
  have he : (Fintype.card V : ℝ) - (Fintype.card F : ℝ) = Fintype.card G.Block := by
    apply sub_eq_iff_eq_add.mpr
    rw [← Nat.cast_add,G.card_block_add_free hm]
  rw [← he,mul_sub,← G.sum_excess]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => G.excess_nonneg hV hx v

omit [DecidableEq E] in
/-- Each paid cycle removes at least two units of degree slack from the
vertices eligible to pay for later operations. -/
theorem remaining_drop (hV : 2 ≤ Fintype.card V) (ha : A.Nonempty)
    (h0 : ∀ e, 0 ≤ x e) (hx : G.CutBounds x)
    (hc : ChargeSet (graph G A hm o ∅) (matching G A) none D B)
    (gain : gallaiD (graph G A hm o ∅) ∪ B ⊆ gallaiD (graph G A hm o S)) :
    remaining G A hm o x S + 2 ≤ remaining G A hm o x ∅ := by
  let p := project G A hm o
  let T := Contraction.lift p B
  have he : (∑ v ∈ T, G.excess x v) = ∑ b ∈ B, weight G A hm o x b := by
    have hmap : ∀ v ∈ T, p v ∈ B := fun _ h => (Contraction.mem_lift _).mp h
    rw [← sum_fiberwise_of_maps_to hmap (G.excess x)]
    refine sum_congr rfl fun b hb => ?_
    have hn := separator_inflexible G A hm o (hc.separator hb)
    rw [weight,ite_eq_right hn,Contraction.aggregate]
    refine sum_congr ?_ fun _ _ => rfl
    ext v
    simp only [mem_filter,mem_univ,true_and,T,Contraction.mem_lift]
    exact ⟨And.right,fun h => ⟨(show p v = b from h).symm ▸ hb,h⟩⟩
  have hdis : Disjoint (eligible G A hm o S) T := by
    refine disjoint_left.mpr fun v hv ht => ?_
    exact (mem_filter.mp hv).2.2 (gain (mem_union_right _ ((Contraction.mem_lift _).mp ht)))
  have hsub : eligible G A hm o S ∪ T ⊆ eligible G A hm o ∅ := by
    intro v hv
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_union.mp hv with h | h
    · exact ⟨(mem_filter.mp h).2.1,fun h' => (mem_filter.mp h).2.2 (gain (mem_union_left _ h'))⟩
    · have hB := (Contraction.mem_lift _).mp h
      exact ⟨paired_of_genuine G A hm o (separator_inflexible G A hm o (hc.separator hB)),
        disjoint_right.mp hc.fresh hB⟩
  have hle := sum_le_sum_of_subset_of_nonneg hsub
    (f := G.excess x) (fun v _ _ => G.excess_nonneg hV hx v)
  rw [sum_union hdis,he] at hle
  exact (add_le_add le_rfl (charge_unboxed G A hm o ha h0 hx hc)).trans hle

end MAP.Endpoint
