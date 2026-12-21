/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.ThreeSectors
public import MAP.SingleSector
public import MAP.Nested

/-!
# Rounding odd capacities in pairs

When the middle sector stays intact and one outer sector stays intact,
one boundary pays for its deletion on every cut. A second promotion
is needed only on a tight cut. The two payments are distinct because
only one of them touches the remaining outer sector.
-/

@[expose] public section
namespace MAP.EvenCuts

open Finset Cslib.Multigraph Cslib.WeightedCut

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : E → Sym2 V} {w : E → ℕ} {k : ℕ} {A D C T : Finset V}
    {e f p q : E}

omit [Fintype E] in
private theorem pair_count (J : Finset E) (hne : e ≠ q) :
    (J ∩ {e,q}).card = (if e ∈ J then 1 else 0) + (if q ∈ J then 1 else 0) := by
  have hd : Disjoint ({e} : Finset E) {q} := by simp [hne]
  rw [← singleton_union,inter_union_distrib_left,
    card_union_of_disjoint (hd.mono inter_subset_right inter_subset_right)]
  by_cases he : e ∈ J <;> by_cases hq : q ∈ J <;> simp [he,hq]

private theorem compensate_two (hs : Safe G w k) (ht : IsNonTrivialCut T)
    {U : Finset E} (heq : e ≠ q) (hfp : f ≠ p) (hf : f ∈ U) (hp : p ∈ U)
    (h1 : Tight G w k T → e ∈ edgeCut G T → f ∈ edgeCut G T)
    (h2 : q ∈ edgeCut G T → p ∈ edgeCut G T) :
    k + (edgeCut G T ∩ {e,q}).card ≤ cap G w T + (edgeCut G T ∩ U).card := by
  have hsub : ({f,p} : Finset E) ⊆ U := insert_subset hf (singleton_subset_iff.mpr hp)
  refine le_trans ?_ (Nat.add_le_add_left (card_le_card (inter_subset_inter_left hsub)) _)
  rw [pair_count _ heq,pair_count _ hfp]
  have hmin := hs T ht
  have ha : k + (if e ∈ edgeCut G T then 1 else 0) ≤
      cap G w T + (if f ∈ edgeCut G T then 1 else 0) := by
    by_cases hc : cap G w T = k
    · have h := h1 ⟨ht,hc⟩
      by_cases hh : e ∈ edgeCut G T
      · simp [hc,hh,h hh]
      · simp [hc,hh]
    · split_ifs <;> omega
  have hb : (if q ∈ edgeCut G T then 1 else 0) ≤
      (if p ∈ edgeCut G T then 1 else 0) := by
    by_cases h : q ∈ edgeCut G T
    · simp [h,h2 h]
    · simp [h]
  omega

theorem boundary_quad_move (hs : Safe G w k) (hk : 4 ∣ k)
    (hA : Tight G w k A) (hD : Tight G w k D) (hC : Tight G w k C)
    (had : Disjoint A D) (hdc : Disjoint D C) (hac : Disjoint A C)
    (hia : ¬ Internal G w A) (hic : ¬ Internal G w C)
    (quad : BoundaryQuad G w k A D C) :
    ∃ L U, Move G w k L U := by
  obtain ⟨e,f,p,q,he,hf,hp,hq,el,fl,pl,ql,hef,hpq,hep,heq,hfp,hfq,
    hpPe,hfPq,hfn⟩ := quad
  obtain ⟨a,ha,hae,haA,ca⟩ :=
    sector_promotion hs hk hA hia (boundary_cut_left had el) he
  obtain ⟨b,hb,hbq,hbC,cb⟩ :=
    sector_promotion hs hk hC hic (boundary_cut hdc ql) hq
  have haq : a ≠ q := fun h => boundary_not_cut had.symm hac.symm ql (h ▸ haA)
  have hap : a ≠ p := fun h => boundary_not_cut had.symm hac.symm pl (h ▸ haA)
  have hbe : b ≠ e := fun h => boundary_not_cut hac hdc el (h ▸ hbC)
  have hbf : b ≠ f := fun h => boundary_not_cut hac hdc fl (h ▸ hbC)
  let U : Finset E := {f,p,a,b}
  have down : ({e,q} : Finset E) ⊆ candidates w := insert_subset he (singleton_subset_iff.mpr hq)
  have up : U ⊆ candidates w :=
    insert_subset hf (insert_subset hp (insert_subset ha (singleton_subset_iff.mpr hb)))
  have dis : Disjoint {e,q} U := by
    simp [U,hef.symm,hep.symm,hae,hbe,hfq,hpq,haq,hbq]
  have size : ({e,q} : Finset E).card = 2 := by simp [heq]
  refine ⟨{e,q},U,down,up,dis,.inr size,?_,?_⟩
  · rw [size]
    have h1 := card_insert_le f ({p,a,b} : Finset E)
    have h2 := card_insert_le p ({a,b} : Finset E)
    have h3 := card_insert_le a ({b} : Finset E)
    rw [card_singleton] at h3
    unfold U
    omega
  have heD := boundary_cut had el
  have hfD := boundary_cut had fl
  have hpD := boundary_cut_left hdc pl
  have hqD := boundary_cut_left hdc ql
  have balance (T : Finset V) := cap_change G w {e,q} U down dis T
  have hu : ({f,p} : Finset E) ⊆ U := by simp [U]
  have inside (T : Finset V) (ht : IsNonTrivialCut T) (htd : T ⊆ D) :
      k ≤ cap G (change w {e,q} U) T := by
    have h := double_inside hs hD heD hqD hfp hpD hfD hpPe hfPq hfn ht htd
    have hle : (edgeCut G T ∩ {f,p}).card ≤ (edgeCut G T ∩ U).card :=
      card_le_card (inter_subset_inter_left hu)
    have := balance T
    omega
  intro T ht
  by_cases hd : Splits T D
  · by_cases hc : Crossing D T
    · exact crossing_after_change hs hD hc (insert_subset heD (singleton_subset_iff.mpr hqD)) U
    rcases hd.orient hc with h | h
    · exact inside T ht h
    · rw [← cap_compl]
      exact inside _ (nontrivial_compl ht) h
  have finish : k + (edgeCut G T ∩ {e,q}).card ≤
      cap G w T + (edgeCut G T ∩ U).card → k ≤ cap G (change w {e,q} U) T := by
    rw [← balance]
    exact Nat.le_of_add_le_add_right
  by_cases hta : Splits T A
  · by_cases htc : Splits T C
    · exact outer_split_after_change hs hA hC had hdc hac el ql hta htc U
    exact finish (compensate_two hs ht heq hap (by simp [U]) (by simp [U])
      (fun h h' => ca T h h' hta) (boundary_transfer ql pl hd htc))
  apply finish
  by_cases htc : Splits T C
  · rw [show ({e,q} : Finset E) = {q,e} by exact pair_comm _ _]
    exact compensate_two hs ht heq.symm hbf (by simp [U]) (by simp [U])
      (fun h h' => cb T h h' htc) (boundary_transfer el fl hta hd)
  exact compensate_two hs ht heq hfp (by simp [U]) (by simp [U])
    (fun _ => boundary_transfer el fl hta hd) (boundary_transfer ql pl hd htc)

/-- The structural move of Lemma 8.1. -/
theorem move_exists (hs : Safe G w k) (hk : 4 ∣ k) (hc : (candidates w).Nonempty) :
    ∃ L U, Move G w k L U := by
  rcases nested_or_crossing hs (by omega) hc with done |
    ⟨R,S,U,hsr,hur,hS,hU,hcr,hmin,hi,hreg⟩
  · exact done
  obtain ⟨A,D,C,e,hA,hD,hC,hia,hid,hic,had,hdc,hac,hl,hr,he,hel⟩ :=
    three_sectors hs hk hsr hur hS hU hcr hmin hi hreg
  rcases boundary_choice hs hk hD hid had hdc hac hl hr he hel with hab | hcb | quad
  · exact boundary_pair_move hs hk hA hD had hia hid hab
  · exact boundary_pair_move hs hk hC hD hdc.symm hic hid hcb
  · exact boundary_quad_move hs hk hA hD hC had hdc hac hia hic quad

/-- All odd capacities are rounded and at least one third round down. -/
theorem round_even (hs : Safe G w k) (hk : 4 ∣ k) :
    ∃ D U, Disjoint D U ∧ D ∪ U = candidates w ∧
      (candidates w).card ≤ 3 * D.card ∧ Safe G (change w D U) k :=
  round_of_moves G w k hs (fun _ hz => move_exists hz hk)

end MAP.EvenCuts
