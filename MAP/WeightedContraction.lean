/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.WeightedGlue
public import MAP.Contraction

/-!
# Lifting weighted solutions from a contraction

The vertex set of a child consists of the retained shore and one extra
vertex for the contracted complement. A surviving paid label is the
original label together with the proof that projection preserves distinct
endpoints. This gives exactly the visibility condition used in gluing.
-/

@[expose] public section
namespace MAP.Weighted

open Finset Cslib.Multigraph Cslib.WeightedCut MAP.Contraction MAP.EvenCuts

variable {V F E I : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq E] {G : Network V F E} {S U : Finset V}

/-- Scaled cut inequalities for fixed labels F and half-links E. -/
def HalfSafe (G : Network V F E) : Prop :=
  ∀ T : Finset V, IsNonTrivialCut T →
    4 ≤ 2 * (edgeCut G.free T).card + (edgeCut G.paid T).card

/-- Keep each vertex of the designated shore separate. -/
def keep (S : Finset V) (v : V) : Option S :=
  if h : v ∈ S then some ⟨v,h⟩ else none

omit [Fintype V] in
theorem keep_inj {v w : V} (hv : v ∈ S) (h : keep S v = keep S w) : v = w := by
  by_cases hw : w ∈ S
  · simpa [keep,hv,hw,Subtype.ext_iff] using h
  · simp [keep,hv,hw] at h

theorem keep_surjective (hs : Sᶜ.Nonempty) : Function.Surjective (keep S) := by
  rintro (_ | ⟨v,hv⟩)
  · obtain ⟨v,hv⟩ := hs
    exact ⟨v,by simp [keep,mem_compl.mp hv]⟩
  · exact ⟨v,by simp [keep,hv]⟩

omit [Fintype V] [Fintype F] [Fintype E] [DecidableEq E] in
theorem visible_iff_live {e : E} :
    Visible G S e ↔ ¬ ((G.paid e).map (keep S)).IsDiag := by
  obtain ⟨v,w,he⟩ : ∃ v w, G.paid e = s(v,w) := by
    obtain ⟨v,w⟩ := G.paid e
    exact ⟨v,w,rfl⟩
  have hn := G.paid_loopless e
  rw [he,Sym2.mk_isDiag_iff] at hn
  rw [Visible,he,Sym2.map_mk,Sym2.mk_isDiag_iff]
  constructor
  · rintro ⟨u,hu,hu'⟩ h
    rcases Sym2.mem_iff.mp hu' with rfl | rfl
    · exact hn (keep_inj hu h)
    · exact hn (keep_inj hu h.symm).symm
  · intro hn'
    by_cases hv : v ∈ S
    · exact ⟨v,hv,by simp⟩
    by_cases hw : w ∈ S
    · exact ⟨w,hw,by simp⟩
    exact (hn' (by simp [keep,hv,hw])).elim

omit [DecidableEq E] in
theorem HalfSafe.contract (h : HalfSafe G) (hs : Sᶜ.Nonempty) :
    HalfSafe (G.contract (keep S)) := by
  intro T ht
  simp only [Network.contract,card_edgeCut]
  exact h _ (nontrivial_lift _ (keep_surjective hs) ht)

private theorem image_cut (hu : U ⊆ S) (hne : U.Nonempty) :
    IsNonTrivialCut (U.image (keep S)) ∧ lift (keep S) (U.image (keep S)) = U := by
  constructor
  · refine ⟨hne.image _,?_⟩
    intro he
    have hn : none ∈ U.image (keep S) := he.symm ▸ mem_univ _
    obtain ⟨v,hv,hv'⟩ := mem_image.mp hn
    simp [keep,hu hv] at hv'
  · ext v
    rw [mem_lift,mem_image]
    constructor
    · rintro ⟨w,hw,he⟩
      exact keep_inj (hu hw) he ▸ hw
    · exact fun hv => ⟨v,hv,rfl⟩

theorem local_of_contract {P : Finset (Live G.paid (keep S))}
    (h : (G.contract (keep S)).Feasible P) :
    Local G S (P.map (original G.paid (keep S))) := by
  intro U hu hne
  obtain ⟨ht,hl⟩ := image_cut hu hne
  have hc := h _ ht
  simp only [Network.contract,card_edgeCut,hl] at hc
  rw [← card_map (original G.paid (keep S)) (s := _ ∩ P),map_inter,map_edgeCut,hl] at hc
  exact hc

/-- View a law on the actual contracted network on the original labels.
The lift has zero mass on deleted loops and the prescribed marginal on
every visible edge, including both paid boundary labels. -/
theorem Law.lift {p : E → ℝ} {s : Finset I} {μ : I → ℝ}
    {L : I → Finset (Live G.paid (keep S))}
    (h : Law (G.contract (keep S)) (fun e => p e.val) s μ L) :
    LocalLaw G S p s μ (fun i => (L i).map (original G.paid (keep S))) := by
  refine ⟨h.pos,h.total,fun i hi => local_of_contract (h.feasible i hi),?_⟩
  intro e he
  let z : Live G.paid (keep S) := ⟨e,visible_iff_live.mp he⟩
  have hm (i : I) : e ∈ (L i).map (original G.paid (keep S)) ↔ z ∈ L i :=
    mem_map' (original G.paid (keep S)) (a := z) (s := L i)
  simpa only [hm] using h.marginal z

end MAP.Weighted
