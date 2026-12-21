/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.RevHalfSlack
public import MAP.ThreeSectors
public import MAP.Nested

/-!
# Rounding by one or two deletions

The crossing case uses the single sector refinement in three_sectors.
When neither boundary permits a single deletion, pair two candidates
with their opposite partners. The same cut estimate applies inside
and outside the middle sector.
-/

@[expose] public section
namespace MAP.EvenCuts.RevHalf

open Finset Cslib.Multigraph Cslib.WeightedCut

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : E → Sym2 V} {w : E → ℕ} {k : ℕ} {A D C T : Finset V}
    {e f p q : E} {U : Finset E}

omit [Fintype E] in
private theorem count (J : Finset E) (hne : e ≠ q) :
    (J ∩ {e,q}).card = (if e ∈ J then 1 else 0) + (if q ∈ J then 1 else 0) := by
  have hd : Disjoint ({e} : Finset E) {q} := by simp [hne]
  rw [← singleton_union,inter_union_distrib_left,
    card_union_of_disjoint (hd.mono inter_subset_right inter_subset_right)]
  by_cases he : e ∈ J <;> by_cases hq : q ∈ J <;> simp [he,hq]

/-- On a tight cut each deletion needs its own promotion. On all other
cuts it suffices to bound the slack if both promotions are missed. -/
private theorem balance (hs : Safe G w k) (ht : IsNonTrivialCut T)
    (heq : e ≠ q) (hfp : f ≠ p) (hf : f ∈ U) (hp : p ∈ U)
    (h1 : Tight G w k T → e ∈ edgeCut G T → f ∈ edgeCut G T)
    (h2 : Tight G w k T → q ∈ edgeCut G T → p ∈ edgeCut G T)
    (slack : e ∈ edgeCut G T → q ∈ edgeCut G T → f ∉ edgeCut G T →
      p ∉ edgeCut G T → k + 2 ≤ cap G w T) :
    k + (edgeCut G T ∩ {e,q}).card ≤ cap G w T + (edgeCut G T ∩ U).card := by
  have sub : ({f,p} : Finset E) ⊆ U := insert_subset hf (singleton_subset_iff.mpr hp)
  refine le_trans ?_ (Nat.add_le_add_left (card_le_card (inter_subset_inter_left sub)) _)
  rw [count _ heq,count _ hfp]
  have hmin := hs T ht
  have he (hc : cap G w T = k) := h1 ⟨ht,hc⟩
  have hq (hc : cap G w T = k) := h2 ⟨ht,hc⟩
  split_ifs <;> grind

/-- An intact boundary compensates its deletion on every cut. -/
private theorem intact (hs : Safe G w k) (ht : IsNonTrivialCut T)
    (heq : e ≠ q) (hfp : f ≠ p) (hf : f ∈ U) (hp : p ∈ U)
    (h1 : Tight G w k T → e ∈ edgeCut G T → f ∈ edgeCut G T)
    (h2 : q ∈ edgeCut G T → p ∈ edgeCut G T) :
    k + (edgeCut G T ∩ {e,q}).card ≤ cap G w T + (edgeCut G T ∩ U).card :=
  balance hs ht heq hfp hf hp h1 (fun _ => h2)
    (fun _ hq _ h => (h (h2 hq)).elim)

/-- Delete e and q, promote p and f, and protect the two outer endpoints. -/
theorem paired_move (hs : Safe G w k) (hk : 4 ∣ k)
    (hA : Tight G w k A) (hD : Tight G w k D) (hC : Tight G w k C)
    (had : Disjoint A D) (hdc : Disjoint D C) (hac : Disjoint A C)
    (hia : ¬ Internal G w A) (hid : ¬ Internal G w D) (hic : ¬ Internal G w C)
    (el : e ∈ links G A D) (fl : f ∈ links G A D)
    (pl : p ∈ links G D C) (ql : q ∈ links G D C)
    (ep : Partners G w k D e p) (qf : Partners G w k D q f) (hef : e ≠ f) :
    ∃ U, Move G w k {e,q} U ∧ f ∈ U ∧ p ∈ U := by
  have hd := disjoint_left.mp (disjoint_boundaries G had hac)
  have heq : e ≠ q := fun h => hd el (h.symm ▸ ql)
  have hfp : f ≠ p := fun h => hd fl (h.symm ▸ pl)
  have hpq : p ≠ q := by
    rintro rfl
    exact hef (ep.symm.unique qf)
  obtain ⟨a,ha,hae,haA,ca⟩ := sector_promotion hs hk hA hia (boundary_cut_left had el) ep.left
  obtain ⟨b,hb,hbq,hbC,cb⟩ := sector_promotion hs hk hC hic (boundary_cut hdc ql) qf.left
  have haq : a ≠ q := fun h => boundary_not_cut had.symm hac.symm ql (h ▸ haA)
  have hap : a ≠ p := fun h => boundary_not_cut had.symm hac.symm pl (h ▸ haA)
  have hbe : b ≠ e := fun h => boundary_not_cut hac hdc el (h ▸ hbC)
  have hbf : b ≠ f := fun h => boundary_not_cut hac hdc fl (h ▸ hbC)
  let U : Finset E := {f,p,a,b}
  have down : ({e,q} : Finset E) ⊆ candidates w :=
    insert_subset ep.left (singleton_subset_iff.mpr qf.left)
  have up : U ⊆ candidates w :=
    insert_subset qf.right (insert_subset ep.right (insert_subset ha (singleton_subset_iff.mpr hb)))
  have dis : Disjoint {e,q} U := by
    simp [U,hef.symm,ep.ne.symm,hae,hbe,qf.ne.symm,hpq,haq,hbq]
  have size : ({e,q} : Finset E).card = 2 := by simp [heq]
  have fu : f ∈ U := by simp [U]
  have pu : p ∈ U := by simp [U]
  refine ⟨U,⟨down,up,dis,.inr size,?_,?_⟩,fu,pu⟩
  · rw [size]
    have h1 := card_insert_le f ({p,a,b} : Finset E)
    have h2 := card_insert_le p ({a,b} : Finset E)
    have h3 := card_insert_le a ({b} : Finset E)
    rw [card_singleton] at h3
    unfold U
    omega
  have pay {T : Finset V} (h : k + (edgeCut G T ∩ {e,q}).card ≤
      cap G w T + (edgeCut G T ∩ U).card) : k ≤ cap G (change w {e,q} U) T := by
    rw [← cap_change G w _ _ down dis T] at h
    exact Nat.le_of_add_le_add_right h
  have inside (T : Finset V) (ht : IsNonTrivialCut T) (sub : T ⊆ D) :
      k ≤ cap G (change w {e,q} U) T :=
    pay (balance hs ht heq hfp.symm pu fu
      (ep.cover hs hD hid sub) (qf.cover hs hD hid sub)
      (two_slack hs hD hid ep qf hef hfp sub))
  intro T ht
  by_cases td : Splits T D
  · by_cases hc : Crossing D T
    · exact crossing_after_change hs hD hc
        (insert_subset (ep.leaves hid) (singleton_subset_iff.mpr (qf.leaves hid))) U
    rcases td.orient hc with h | h
    · exact inside T ht h
    · rw [← cap_compl]
      exact inside _ (nontrivial_compl ht) h
  by_cases ta : Splits T A
  · by_cases tc : Splits T C
    · exact outer_split_after_change hs hA hC had hdc hac el ql ta tc U
    exact pay (intact hs ht heq hap (by simp [U]) pu
      (fun h h' => ca T h h' ta) (boundary_transfer ql pl td tc))
  apply pay
  by_cases tc : Splits T C
  · rw [show ({e,q} : Finset E) = {q,e} by exact pair_comm _ _]
    exact intact hs ht heq.symm hbf (by simp [U]) fu
      (fun h h' => cb T h h' tc) (boundary_transfer el fl ta td)
  exact intact hs ht heq hfp fu pu
    (fun _ => boundary_transfer el fl ta td) (boundary_transfer ql pl td tc)

/-- Shrink just the third sector. If neither boundary permits one
deletion, the first boundary has even capacity and at least two
candidates, whose partners give a two-deletion move. -/
theorem move_exists (hs : Safe G w k) (hk : 4 ∣ k) (hc : (candidates w).Nonempty) :
    ∃ L U, Move G w k L U := by
  rcases nested_or_crossing hs (by omega) hc with done |
    ⟨R,S,Y,hsr,hyr,hS,hY,hcr,hmin,hi,hreg⟩
  · exact done
  obtain ⟨A,D,C,e,hA,hD,hC,hia,hid,hic,had,hdc,hac,hl,hr,he,el⟩ :=
    three_sectors hs hk hsr hyr hS hY hcr hmin hi hreg
  by_cases hn : BoundaryPair G w k A D
  · exact boundary_pair_move hs hk hA hD had hia hid hn
  by_cases hm : BoundaryPair G w k C D
  · exact boundary_pair_move hs hk hC hD hdc.symm hic hid hm
  have hpar : (links G A D ∩ candidates w).card % 2 = 0 := by
    rw [← between_parity,hl]
    omega
  obtain ⟨f,hf',hfe⟩ := other_of_even hpar (mem_inter.mpr ⟨el,he⟩)
  obtain ⟨fl,hf⟩ := mem_inter.mp hf'
  obtain ⟨p,pl,ep⟩ := (unique_partner hs hk hD hid had hdc hac hl hr hn hm he el).exists
  obtain ⟨q,ql,fq⟩ := (unique_partner hs hk hD hid had hdc hac hl hr hn hm hf fl).exists
  obtain ⟨U,m,_⟩ := paired_move hs hk hA hD hC had hdc hac hia hid hic
    el fl pl ql ep fq.symm hfe.symm
  exact ⟨_,U,m⟩

/-- Round all odd labels with at least one third rounded down. -/
theorem round_even (hs : Safe G w k) (hk : 4 ∣ k) :
    ∃ L U, Disjoint L U ∧ L ∪ U = candidates w ∧
      (candidates w).card ≤ 3 * L.card ∧ Safe G (change w L U) k :=
  round_of_moves G w k hs (fun _ hz => move_exists hz hk)

end MAP.EvenCuts.RevHalf
