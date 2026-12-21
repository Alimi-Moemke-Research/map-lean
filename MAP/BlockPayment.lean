/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.BlockComponent
public import MAP.ContactBlock
public import MAP.EarPayment
public import MAP.RevPayment

/-!
# Paying for a connected set of newly active blocks

Associate each contact label with all representatives of its inactive
block. A connected set of blocks joining contacts on opposite sides
of the partition lifts to a connected set containing both fibers.
Removing these representatives activates exactly the chosen blocks.
-/

@[expose] public section
open Finset MAP.Matching MAP.Contraction
open Cslib.Combinatorics.HamiltonianAndGallai

namespace MAP.Twins

/-- Deleting all representatives of R inside the component over D gives
the new inactive set after adding R to the active blocks. -/
theorem inactive_remove {U W : Type} [Fintype U] [DecidableEq U] [DecidableEq W]
    (π : U → W) (A : Finset W) {D R : Finset W} (hR : R ⊆ D) :
    univ.filter (fun u => π u ∉ A) \
        (lift (fun u : (lift π D : Set U) => π u.val) R).map (incl (lift π D)) =
      univ.filter (fun u => π u ∉ A ∪ R) := by
  have he : (lift (fun u : (lift π D : Set U) => π u.val) R).map (incl (lift π D)) =
      lift π R := by
    ext u
    rw [mem_map,mem_lift]
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact (mem_lift (fun u : (lift π D : Set U) => π u.val)).mp hv
    · intro hu
      exact ⟨⟨u,(mem_lift π).mpr (hR hu)⟩,(mem_lift _).mpr hu,rfl⟩
  rw [he]
  ext u
  simp [not_or]

end MAP.Twins

namespace MAP.Endpoint

variable {V F E U : Type} [Fintype V] [Fintype F] [Fintype E] [Fintype U]
    [DecidableEq V] [DecidableEq F] [DecidableEq E] [DecidableEq U]
    (G : Network V F E) (A : Finset G.Block) (hm : G.FreeMatching) (D : Finset G.Block)
    {K : SimpleGraph U} [DecidableRel K.Adj] {π : U → G.Block}

/-- A partition of the paid contacts of an inactive block component.
Every connected subset joining the two sides satisfies the potential
inequality, simultaneously for all admissible values of the charge. -/
theorem block_payment (hπ : Function.Surjective π)
    (hadj : ∀ a b, K.Adj a b ↔ a ≠ b ∧ (π a = π b ∨ (G.blockGraph hm).Adj (π a) (π b)))
    (hD : D ⊆ univ \ A)
    (dsep : ∀ x ∈ D, ∀ y ∈ (univ \ A) \ D, ¬ (G.blockGraph hm).Adj x y)
    (dconn : ((G.blockGraph hm).induce (D : Set G.Block)).Connected)
    (hfc : IsFactorCritical K) (hfull : G.Feasible univ) (hA : A.Nonempty) :
    ∃ T : Finset (Contact G A hm D), T.Nonempty ∧ T ≠ univ ∧
      ∀ a ∈ T, ∀ b ∉ T, ∀ R : Finset G.Block, R ⊆ D →
        block G A hm D a ∈ R → block G A hm D b ∈ R →
        ((G.blockGraph hm).induce (R : Set G.Block)).Connected →
          ∀ n t : ℕ, t ≤ n →
            potential K (univ.filter (fun u => π u ∉ A ∪ R)) (n - t) + (t + 1) ≤
              potential K (univ.filter (fun u => π u ∉ A)) n := by
  let C := lift π D
  let q := fun u : (C : Set U) => π u.val
  let B := fun c : Contact G A hm D => lift q {block G A hm D c}
  obtain ⟨x⟩ := dconn.nonempty
  let := contact_nontrivial G A hm D hfull hA ⟨x.val,x.property⟩ hD
  obtain ⟨hC,sep,_⟩ := G.block_component hm hπ hadj hD dsep dconn
  have hne (c : Contact G A hm D) : (B c).Nonempty := by
    obtain ⟨u,hu⟩ := hπ (block G A hm D c)
    have h : u ∈ C := (mem_lift π).mpr (hu.symm ▸ block_mem G A hm D c)
    exact ⟨⟨u,h⟩,(mem_lift q).mpr (mem_singleton.mpr hu)⟩
  have hex : ∀ v : (C : Set U), ∀ w ∉ univ.filter (fun u => π u ∉ A),
      K.Adj v.val w → ∃ c, v ∈ B c := by
    intro v w hw he
    have hvD := (mem_lift π).mp v.property
    have hwA : π w ∈ A := by simpa using hw
    have hwD : π w ∉ D := fun h => (mem_sdiff.mp (hD h)).2 hwA
    have h := ((hadj _ _).mp he).2.resolve_left (fun h => hwD (h ▸ hvD))
    obtain ⟨c,hc⟩ := contact_of_exit G A hm D hvD hwD h
    exact ⟨c,(mem_lift q).mpr (mem_singleton.mpr hc.symm)⟩
  obtain ⟨T,ht,ht',pay⟩ := MAP.Revised.paying_partition hfc hC sep B hne hex
  refine ⟨T,ht,ht',?_⟩
  intro a ha b hb R hR hRa hRb hconn n t ht''
  have sub (c : Contact G A hm D) (hc : block G A hm D c ∈ R) : B c ⊆ lift q R := by
    intro v hv
    exact (mem_lift q).mpr (singleton_subset_iff.mpr hc ((mem_lift q).mp hv))
  rw [← Twins.inactive_remove π A hR]
  exact pay a ha b hb (lift q R) (sub a hRa) (sub b hRb)
    (Twins.connected_lift_inside hπ hadj hR hconn) n t ht''

end MAP.Endpoint
