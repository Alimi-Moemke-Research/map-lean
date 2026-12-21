/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.BoundaryPairs
public import MAP.RoundMove

/-!
# One deletion at a sector boundary

Two candidates on the same boundary cross exactly the same cuts that
leave both sectors intact. If one also leaves the smallest tight shore
of the other in the second sector, it covers tight cuts splitting that
sector. A single additional promotion handles the first sector.
-/

@[expose] public section
namespace MAP.EvenCuts

open Finset Cslib.Multigraph

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {G : E → Sym2 V} {w : E → ℕ} {k : ℕ} {A D C T : Finset V} {e f : E}

/-- A label joining disjoint sectors crosses the first sector. -/
theorem boundary_cut_left (had : Disjoint A D) (he : e ∈ links G A D) :
    e ∈ edgeCut G A := by
  rw [links_comm] at he
  exact boundary_cut had.symm he

/-- A boundary joining two sectors avoids any disjoint third sector. -/
theorem boundary_not_cut (hac : Disjoint A C) (hdc : Disjoint D C) (he : e ∈ links G A D) :
    e ∉ edgeCut G C := by
  obtain ⟨a,ha,d,hd,hed⟩ := (mem_links G).mp he
  intro hc
  rcases (mem_cut_of_eq hed).mp hc with h | h
  · exact disjoint_left.mp hac ha h.1
  · exact disjoint_left.mp hdc hd h.1

omit [Fintype V] in
/-- A cut that does not split a sector is constant on it. -/
theorem same_side_of_not_splits (ha : ¬ Splits T A) {x y : V} (hx : x ∈ A) (hy : y ∈ A) :
    x ∈ T ↔ y ∈ T := by
  constructor
  · intro h
    by_contra hn
    exact ha ⟨⟨x,mem_inter.mpr ⟨hx,h⟩⟩,y,mem_sdiff.mpr ⟨hy,hn⟩⟩
  · intro h
    by_contra hn
    exact ha ⟨⟨y,mem_inter.mpr ⟨hy,h⟩⟩,x,mem_sdiff.mpr ⟨hx,hn⟩⟩

/-- When neither sector splits, the whole boundary crosses together. -/
theorem boundary_transfer (he : e ∈ links G A D) (hf : f ∈ links G A D)
    (ha : ¬ Splits T A) (hd : ¬ Splits T D) (het : e ∈ edgeCut G T) :
    f ∈ edgeCut G T := by
  obtain ⟨a,ha',d,hd',hed⟩ := (mem_links G).mp he
  obtain ⟨b,hb,c,hc,hfc⟩ := (mem_links G).mp hf
  rw [mem_cut_of_eq hfc,same_side_of_not_splits ha hb ha',same_side_of_not_splits hd hc hd']
  exact (mem_cut_of_eq hed).mp het

variable [DecidableEq E]

/-- A same-boundary pair permits one deletion and at most two promotions. -/
theorem boundary_pair_move (hs : Safe G w k) (hk : 4 ∣ k)
    (hA : Tight G w k A) (hD : Tight G w k D) (had : Disjoint A D)
    (hia : ¬ Internal G w A) (hid : ¬ Internal G w D) (hp : BoundaryPair G w k A D) :
    ∃ L U, Move G w k L U := by
  obtain ⟨e,f,he,hf,hel,hfl,hef,hfp⟩ := hp
  obtain ⟨p,hp,hpe,_,hcover⟩ :=
    sector_promotion hs hk hA hia (boundary_cut_left had hel) he
  refine ⟨{e},{f,p},move_single G w k hs he
    (insert_subset hf (singleton_subset_iff.mpr hp)) (by simp [hef,hpe.symm]) ?_ ?_⟩
  · simpa only [card_singleton] using card_insert_le f ({p} : Finset E)
  intro T ht het
  by_cases ha : Splits T A
  · exact ⟨p,mem_inter.mpr ⟨hcover T ht het ha,by simp⟩⟩
  refine ⟨f,mem_inter.mpr ⟨?_,mem_insert_self _ _⟩⟩
  by_cases hd : Splits T D
  · exact cover_P hs hD hid (boundary_cut had hel) he hf hfp ht het hd
  exact boundary_transfer hel hfl ha hd het

end MAP.EvenCuts
