/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.SegmentCount

/-!
# Projecting differences to components

Consecutive differences are compatible with all the basis cuts, and
also with each other because none separates terminals of any tree.
Project the enlarged family to one terminal per tree. Its members
that separate no terminals are recovered at the level of paid rows
on links with two terminal endpoints.
-/

@[expose] public section
noncomputable section
namespace MAP.Segment

open Finset MAP.Forest MAP.EvenCuts MAP.TightRows Cslib.Multigraph

variable {V F E : Type} [Fintype V] [DecidableEq V] [Fintype F]
    {G : Network V F E} {K S T W : Finset V} {O : Finset (Finset V)}
    {p : Finset V → V}

def enlarged (G : Network V F E) (p : Finset V → V) (O : Finset (Finset V)) :=
  O ∪ (gaps G p O).image (fun i => i.2.2 \ i.2.1)

theorem mem_enlarged :
    S ∈ enlarged G p O ↔ S ∈ O ∨ ∃ K A B, Gap G p O K A B ∧ B \ A = S := by
  simp only [enlarged,mem_union,mem_image,Prod.exists,mem_gaps]

def orient (r : V) (S : Finset V) := if r ∈ S then Sᶜ else S

theorem orient_avoids (r : V) (S : Finset V) : r ∉ orient r S := by
  by_cases h : r ∈ S <;> simp [orient,h]

theorem Whole.orient (h : Whole G p S) (r : V) : Whole G p (orient r S) := by
  unfold Segment.orient
  split
  · exact h.compl
  · exact h

def names (G : Network V F E) (p : Finset V → V) := (parts G).image p

def project (G : Network V F E) (p : Finset V → V) (S : Finset V) :=
  ((parts G).filter (fun K => p K ∈ S)).biUnion id

def traces (G : Network V F E) (p : Finset V → V) (O : Finset (Finset V)) (r : V) :=
  (enlarged G p O).image fun S => names G p ∩ orient r S

def lifted (G : Network V F E) (p : Finset V → V) (O : Finset (Finset V)) (r : V) :=
  (traces G p O r).image (project G p)

theorem Whole.project_iff (h : Whole G p S) {v : V} (hv : v ∈ terminals G) :
    v ∈ project G p (names G p ∩ S) ↔ v ∈ S := by
  constructor
  · intro hm
    obtain ⟨K,hk,hu⟩ := mem_biUnion.mp hm
    obtain ⟨hk,he⟩ := mem_filter.mp hk
    exact (h K hk v (mem_ends.mpr ⟨hu,hv⟩)).mpr (mem_inter.mp he).2
  · intro hs
    obtain ⟨K,hk,hv'⟩ := part_exists G v
    have hr := (h K hk v (mem_ends.mpr ⟨hv',hv⟩)).mp hs
    exact mem_biUnion.mpr ⟨K,mem_filter.mpr ⟨hk,
      mem_inter.mpr ⟨mem_image_of_mem p hk,hr⟩⟩,hv'⟩

variable [Fintype E] {x : E → ℝ}

theorem Shores.compatible_enlarged (ho : Shores G x O) (hp : Anchors G p)
    (hs : S ∈ enlarged G p O) (ht : T ∈ enlarged G p O) : ¬ Crossing S T := by
  rcases mem_enlarged.mp hs with hs|⟨K,A,B,h,rfl⟩ <;>
    rcases mem_enlarged.mp ht with ht|⟨J,U,W,g,rfl⟩
  · exact ho.compatible _ hs _ ht
  · exact fun hc => ho.difference g.child (mem_slice.mp g.right).1 hs hc.symm
  · exact ho.difference h.child (mem_slice.mp h.right).1 ht
  · have hg {S : Finset V} (hs : S ∈ O) := ho.difference g.child (mem_slice.mp g.right).1 hs
    exact h.compatible (g.whole ho hp) (hg (mem_slice.mp h.left).1) (hg (mem_slice.mp h.right).1)

theorem lifted_count (ho : Shores G x O) (hp : Anchors G p) (r : V) :
    (lifted G p O r).card ≤ 2 * (parts G).card := by
  let D := traces G p O r
  have hl : Laminar.IsLaminar D := by
    intro U hu W hw
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hu
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hw
    have hn := ho.compatible_enlarged hp hs ht
    have hc : ¬ Crossing (orient r S) (orient r T) := by
      unfold orient
      split_ifs
      · exact fun h => hn (by simpa using h.compl_left.compl_right)
      · exact fun h => hn (by simpa using h.compl_left)
      · exact fun h => hn (by simpa using h.compl_right)
      · exact hn
    rcases laminar_at hc (orient_avoids r S) (orient_avoids r T) with hd|h|h
    · exact Or.inl (hd.mono inter_subset_right inter_subset_right)
    · exact Or.inr (Or.inl (inter_subset_inter Subset.rfl h))
    · exact Or.inr (Or.inr (inter_subset_inter Subset.rfl h))
  have hs : ∀ U ∈ D.erase ∅, U ⊆ names G p := by
    intro U hu
    obtain ⟨S,_,rfl⟩ := mem_image.mp (mem_erase.mp hu).2
    exact inter_subset_left
  have h := Laminar.card_bound (hl.mono (erase_subset ∅ D)) hs
    (fun _ hu => ne_empty_iff_nonempty.mp (mem_erase.mp hu).1)
  have he : (D.erase ∅).card = D.card - 1 ∨ (D.erase ∅).card = D.card := by
    by_cases h : ∅ ∈ D
    · exact Or.inl (card_erase_of_mem h)
    · exact Or.inr (by rw [erase_eq_of_notMem h])
  obtain ⟨K,hk,_⟩ := part_exists G r
  have hn := card_pos.mpr (show (parts G).Nonempty from ⟨K,hk⟩)
  have hi : (names G p).card ≤ (parts G).card := card_image_le
  exact card_image_le.trans (show D.card ≤ _ by omega)

variable [DecidableEq E]

theorem Whole.lift (h : Whole G p S) (hs : S ∈ enlarged G p O) (r : V) :
    ∃ T ∈ lifted G p O r, ∀ e ∈ terminalLinks G, row G T e = row G S e := by
  let W := Segment.orient r S
  refine ⟨project G p (names G p ∩ W),
    mem_image_of_mem _ (mem_image_of_mem (fun U => names G p ∩ Segment.orient r U) hs),?_⟩
  intro e he
  have hr : row G W = row G S := by unfold W Segment.orient; split <;> simp
  rw [← hr]
  obtain ⟨a,b,heq⟩ : ∃ a b, G.paid e = s(a,b) := by
    obtain ⟨a,b⟩ := G.paid e
    exact ⟨a,b,rfl⟩
  have ha := (mem_filter.mp he).2 a (by rw [heq]; exact Sym2.mem_mk_left ..)
  have hb := (mem_filter.mp he).2 b (by rw [heq]; exact Sym2.mem_mk_right ..)
  have hw : Whole G p W := h.orient r
  simp only [row,mem_cut_of_eq heq,hw.project_iff ha,hw.project_iff hb]

end MAP.Segment
