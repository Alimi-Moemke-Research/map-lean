/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.EvenCuts

/-!
# Internal candidates and uncrossed regions

A region contains a candidate internally when it contains both endpoints.
If a tight shore splits an uncrossed region, one of its two orientations
is a proper subset of the region.
-/

@[expose] public section
namespace MAP.EvenCuts

open Finset Cslib.Multigraph Cslib.WeightedCut

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (G : E → Sym2 V) (w : E → ℕ) (k : ℕ)

def Internal (S : Finset V) : Prop :=
  ∃ e ∈ candidates w, ∃ a ∈ S, ∃ b ∈ S, G e = s(a,b)

def Uncrossed (S : Finset V) : Prop :=
  ∀ T, Tight G w k T → ¬ Crossing S T

theorem uncrossed_univ : Uncrossed G w k univ := by
  intro T _ h
  obtain ⟨x,hx⟩ := h.2.2.1
  exact (mem_sdiff.mp hx).2 (mem_univ _)

variable {G w k} {R S T : Finset V}

omit [Fintype V] [DecidableEq V] in
theorem Internal.mono (h : Internal G w S) (hst : S ⊆ T) : Internal G w T := by
  obtain ⟨e,he,a,ha,b,hb,hg⟩ := h
  exact ⟨e,he,a,hst ha,b,hst hb,hg⟩

omit [DecidableEq V] in
theorem internal_univ (hc : (candidates w).Nonempty) : Internal G w univ := by
  obtain ⟨e,he⟩ := hc
  obtain ⟨a,b,hab⟩ : ∃ a b, G e = s(a,b) := by
    obtain ⟨a,b⟩ := G e
    exact ⟨a,b,rfl⟩
  exact ⟨e,he,a,mem_univ _,b,mem_univ _,hab⟩

/-- A tight shore splitting an uncrossed region has one side strictly inside it. -/
theorem Uncrossed.orient (hu : Uncrossed G w k R) (ht : Tight G w k T)
    (hin : (R ∩ T).Nonempty) (hout : (R \ T).Nonempty) : T ⊂ R ∨ Tᶜ ⊂ R := by
  obtain ⟨a,ha⟩ := hin
  obtain ⟨b,hb⟩ := hout
  obtain ⟨haR,haT⟩ := mem_inter.mp ha
  obtain ⟨hbR,hbT⟩ := mem_sdiff.mp hb
  by_cases h : T ⊆ R
  · exact .inl ⟨h,fun hi => hbT (hi hbR)⟩
  obtain ⟨x,hx,hxR⟩ := not_subset.mp h
  refine .inr ⟨?_,fun hi => mem_compl.mp (hi haR) haT⟩
  intro y hy
  by_contra hyR
  exact hu T ht ⟨⟨b,hb⟩,⟨a,ha⟩,⟨x,mem_sdiff.mpr ⟨hx,hxR⟩⟩,
    y,mem_compl.mpr (fun h => (mem_union.mp h).elim hyR (mem_compl.mp hy))⟩

end MAP.EvenCuts
