/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.NetworkIso
public import MAP.Unused
import FlexEndpoint

/-!
# Transport of unused charges under a network isomorphism

Each pair of endpoints may have been oriented independently. A permutation
of the two sides in each block makes the projections commute, including
the projection of the unique original vertex in a singleton block.
-/

@[expose] public section
namespace MAP.Network.Iso

open Finset MAP.Endpoint
open Cslib.Combinatorics.HamiltonianAndGallai

variable {V F E V' F' E' : Type} {G : Network V F E} {H : Network V' F' E'}
    (a : Iso G H)

private theorem paid_eq (i : E) (u v : V) :
    H.paid (a.e i) = s(a.v u,a.v v) ↔ G.paid i = s(u,v) := by
  rw [← a.paid]
  change a.v.toEmbedding.sym2Map (G.paid i) = a.v.toEmbedding.sym2Map s(u,v) ↔ _
  exact a.v.toEmbedding.sym2Map.injective.eq_iff

variable [DecidableEq V] [Fintype F]

private theorem side_permutations (hm : G.FreeMatching)
    (o : Orientation G) (o' : Orientation H) :
    ∃ σ : G.Block → Bool ≃ Bool, ∀ b u, G.blockOf hm u = b →
      σ b (o.side u) = o'.side (a.v u) := by
  choose v hv using G.blockOf_surjective hm
  let σ (b : G.Block) := Equiv.swap (o.side (v b)) (o'.side (a.v (v b)))
  refine ⟨σ, fun b u hu => ?_⟩
  have he : σ b (o.side (v b)) = o'.side (a.v (v b)) := Equiv.swap_apply_left ..
  by_cases h : u = v b
  · rw [h,he]
  obtain ⟨i,hi⟩ := (G.same_block_iff hm h).mp (hu.trans (hv b).symm)
  have hn := (σ b).injective.ne (o.separates i _ _ hi)
  have hn' := o'.separates (a.f i) (a.v u) (a.v (v b))
    (by rw [← a.free,hi,Sym2.map_mk])
  rw [he] at hn
  exact (Bool.eq_not_of_ne hn).trans (Bool.eq_not_of_ne hn').symm

variable [DecidableEq F] [DecidableEq F'] [DecidableEq V'] [Fintype F']

/-- A network isomorphism transports the endpoint graph and commutes
with projection, even for independently chosen orientations. -/
theorem endpoint_equiv {A : Finset G.Block} {A' : Finset H.Block}
    (hA : ∀ b, b ∈ A ↔ a.blockEquiv b ∈ A')
    (hm : G.FreeMatching) (hm' : H.FreeMatching)
    (o : Orientation G) (o' : Orientation H) :
    ∃ φ : Point G A ≃ Point H A',
      (∀ u, φ (project G A hm o u) = project H A' hm' o' (a.v u)) ∧
      ∀ p q, (graph G A hm o ∅).Adj p q ↔ (graph H A' hm' o' ∅).Adj (φ p) (φ q) := by
  obtain ⟨σ,hσ⟩ := a.side_permutations hm o o'
  let i : Inactive G A ≃ Inactive H A' :=
    a.blockEquiv.subtypeEquiv (fun b => not_congr (hA b))
  let φ : Point G A ≃ Point H A' :=
    ((Equiv.prodCongrRight (fun b : Inactive G A => σ b.val)).trans
      (Equiv.prodCongr i (Equiv.refl Bool))).optionCongr
  have hp (u : V) : φ (project G A hm o u) = project H A' hm' o' (a.v u) := by
    symm
    rcases h : project G A hm o u with _ | ⟨b,t⟩
    · change _ = none
      rw [project_none,← a.blockOf hm hm',← hA]
      exact (project_none ..).mp h
    · change _ = some (i b, σ b.val t)
      obtain ⟨hu,rfl⟩ := (project_some ..).mp h
      rw [project_some,← a.blockOf hm hm',hu]
      exact ⟨rfl,(hσ _ _ hu).symm⟩
  have ht (p : Point G A) : tag H A' (φ p) = a.blockEquiv.optionCongr (tag G A p) := by
    rcases p with _ | ⟨b,t⟩ <;> rfl
  have hf (b : Option G.Block) :
      flexible H ∅ (a.blockEquiv.optionCongr b) ↔ flexible G ∅ b := by
    rcases b with _ | (f|v) <;> simp [Equiv.optionCongr_apply,flexible]
  have had (u : V) (p : Point G A) :
      Admits H A' hm' o' ∅ (a.v u) (φ p) ↔ Admits G A hm o ∅ u p := by
    simp only [Admits,← hp,ht,Equiv.apply_eq_iff_eq,hf]
  refine ⟨φ,hp,fun p q => ?_⟩
  simp only [graph,Link,ht,ne_eq,Equiv.apply_eq_iff_eq]
  rw [a.e.surjective.exists]
  refine and_congr_right fun _ => or_congr_right (exists_congr fun e => ?_)
  refine and_congr_right fun _ => ?_
  rw [a.v.surjective.exists]
  refine exists_congr fun u => ?_
  rw [a.v.surjective.exists]
  exact exists_congr fun v => by rw [a.paid_eq,had,had]

variable [Fintype V] [Fintype V'] [Fintype E] [Fintype E']
    (r : G.Block) (hm : G.FreeMatching) (hm' : H.FreeMatching)
    (o : Orientation G) (o' : Orientation H) (x : E → ℝ)

theorem eligible_map :
    (eligible G {r} hm o ∅).map a.v.toEmbedding =
      eligible H {a.blockEquiv r} hm' o' ∅ := by
  obtain ⟨φ,hp,ha⟩ := a.endpoint_equiv (A := {r}) (A' := {a.blockEquiv r})
    (fun b => by simp) hm hm' o o'
  ext u
  obtain ⟨v,rfl⟩ := a.v.surjective u
  rw [mem_map_equiv,Equiv.symm_apply_apply]
  simp only [eligible,mem_filter,mem_univ,true_and]
  rw [a.f.surjective.exists,← hp,← Backend.Renumber.gallaiD_map φ ha,mem_map_equiv]
  simp only [a.mem_free,Equiv.symm_apply_apply]

/-- Relabelling preserves the unused excess. -/
theorem remaining :
    Endpoint.remaining H {a.blockEquiv r} hm' o' (x ∘ a.e.symm) ∅ =
      Endpoint.remaining G {r} hm o x ∅ := by
  rw [Endpoint.remaining,Endpoint.remaining,← a.eligible_map r hm hm' o o',sum_map]
  exact sum_congr rfl fun u _ => a.excess x u

/-- All labels incident with an eligible vertex and having positive
weight correspond under the isomorphism, including parallel copies. -/
theorem candidates_map :
    (candidates G {r} hm o x ∅).map a.e.toEmbedding =
      candidates H {a.blockEquiv r} hm' o' (x ∘ a.e.symm) ∅ := by
  ext i
  obtain ⟨e,rfl⟩ := a.e.surjective i
  rw [mem_map_equiv,Equiv.symm_apply_apply]
  simp only [candidates,mem_filter,mem_univ,true_and,Function.comp_apply,Equiv.symm_apply_apply]
  rw [a.v.surjective.exists,← a.eligible_map r hm hm' o o']
  simp only [mem_map_equiv,Equiv.symm_apply_apply,a.mem_paid]

theorem candidates_card :
    (candidates H {a.blockEquiv r} hm' o' (x ∘ a.e.symm) ∅).card =
      (candidates G {r} hm o x ∅).card := by
  rw [← a.candidates_map r hm hm' o o' x,card_map]

end MAP.Network.Iso
