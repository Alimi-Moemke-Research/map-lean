/- SPDX-License-Identifier: Apache-2.0 -/
module

public import SavingRun
public import FaceReduce
public import MAP.SavingBound
import Mathlib.Tactic.Linarith

/-!
# The polynomial-time saving in Theorem B.1

First sparsify the supplied point in the unboxed system. The subsequent
loop keeps the same denominator. It compares weights only by numerator.
The output is listed in the original paid-table order.
-/

@[expose] public section
namespace MAP.Backend.Saving

open Finset MAP.Endpoint MAP.Sparse Turing.MultiTapeTM

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 850000

def solve (z : Input × Face.Point) : List ℕ :=
  let I := z.1
  let p := Face.sparsify I z.2
  let w := weights I.2.2 p
  listedKeys I.2.2 (loop (w,rootKey I) I I.1.length)

theorem solve_time :
    ComputableInPolyTime solve (encProd encInput Face.encPoint) encNames := by
  have i := ComputableInPolyTime.fst encInput Face.encPoint
  have w := weights_polytime.comp (i.snd'.snd'.prod Face.sparsify_time)
  have ys := loop_time.comp ((w.prod (rootKey_polytime.comp i)).prod i)
  have s := listedKeys_polytime.comp (i.snd'.snd'.prod ys)
  dsimp only [Function.comp_def] at s
  exact s

theorem vertex_count (I : Input) : Fintype.card (Vtx I) ≤ I.1.length := by
  rw [← card_univ,← card_image_of_injective _ Subtype.val_injective]
  refine (card_le_card ?_).trans (List.toFinset_card_le I.1)
  exact image_subset_iff.mpr fun v _ => List.mem_toFinset.mpr v.property

/-- The sparse support contains at most four times the number of blocks
minus three labels. Retaining this correction gives a bound for every
slope used in the analysis of the same execution. -/
theorem solve_budget (I : Input) (h : Valid I) (p : Face.Point) (hi : (network I h).IsInstance)
    (hp : p.1.length = I.2.2.length) (hd : 0 < p.2) (h0 : ∀ e, 0 ≤ Face.decode I h p e)
    (hx : (network I h).CutBounds (Face.decode I h p)) :
    let ys := solve (I,p)
    let L := ∑ e, Face.decode I h p e
    let G := network I h
    ys.Nodup ∧ (∀ k ∈ ys, k ∈ I.2.2.map Prod.fst) ∧
    G.Feasible (selection I.2.2 ys) ∧
    ∀ a : ℝ, a ≤ 1 →
      2 * (ys.length : ℝ) ≤ 2 * m G + L + (1 - a) * (2 * (L - m G)) +
        a ^ 2 * (4 * (m G : ℝ) - 3) := by
  let G := network I h
  let x := Face.decode I h p
  let q := Face.sparsify I p
  let y := Face.decode I h q
  let w := weights I.2.2 q
  obtain ⟨hlen,hden,hy0,hy,hyx,hsp⟩ := Face.sparsify_spec I h p hp hd h0 hx
  have hw : value (t := I.2.2) w q.2 = y := value_decode I h q hlen hden hy0
  obtain ⟨r,hr⟩ := rootKey_spec I h hi
  let o := rowOrientation I h hi.2.1
  let ys := loop (w,(representative I h r).val) I I.1.length
  have hs : solve (I,p) = listedKeys I.2.2 ys := by
    unfold solve
    dsimp only
    rw [hr]
  have hsub := listedKeys_sublist I.2.2 ys
  have hnodup := h.2.1.sublist hsub
  have hrun (a : ℝ) (ha : a ≤ 1) := loop_spec w q.2 a ha I.1.length I h hi r
    (by rw [hw]; exact hy) (vertex_count I)
  rw [hs]
  refine ⟨hnodup,fun _ hk => hsub.subset hk,?_,?_⟩
  · rw [selection_listedKeys]
    exact (hrun 0 zero_le_one).1
  rw [← selection_card h.2 hnodup (fun _ hk => hsub.subset hk),selection_listedKeys]
  intro a ha
  have hcost := (hrun a ha).2
  rw [hw] at hcost
  have he := remaining_le G {r} hi.2.1 o (S := ∅) hi.1 hy
  have hm' : Fintype.card G.Block = m G := G.card_block hi.2.1
  rw [hm'] at he hcost
  have he' : remaining G {r} hi.2.1 o y ∅ ≤ 2 * ((∑ e, x e) - m G) :=
    by linarith only [he,hyx]
  have hs : candidates G {r} hi.2.1 o y ∅ ⊆ BasicPoint.support y :=
    fun e he => BasicPoint.mem_support.mpr (mem_filter.mp he).2.1
  have hs' : ((candidates G {r} hi.2.1 o y ∅).card : ℝ) ≤ 4 * (m G : ℝ) - 3 := by
    rw [le_sub_iff_add_le]
    have hcard := (card_le_card hs).trans hsp
    have hv := hi.1
    have hfree := G.free_count hi.2.1
    exact_mod_cast (show (candidates G {r} hi.2.1 o y ∅).card + 3 ≤ 4 * m G by
      unfold m
      omega)
  dsimp only [ys,G,x,o,q,y,w] at hcost hyx he' hs' ⊢
  linarith only [hcost,hyx,mul_le_mul_of_nonneg_left he' (sub_nonneg.mpr ha),
    mul_le_mul_of_nonneg_left hs' (sq_nonneg a)]

/-- The box constraint on the supplied rational point is unnecessary.
The full labelled graph must itself be feasible. -/
theorem quadratic_polytime :
    ComputableInPolyTime solve (encProd encInput Face.encPoint) encNames ∧
    ∀ (I : Input) (h : Valid I) (p : Face.Point), (network I h).IsInstance →
      p.1.length = I.2.2.length → 0 < p.2 → (∀ e, 0 ≤ Face.decode I h p e) →
      (network I h).CutBounds (Face.decode I h p) →
      let ys := solve (I,p)
      let L := ∑ e, Face.decode I h p e
      let G := network I h
      ys.Nodup ∧ (∀ k ∈ ys, k ∈ I.2.2.map Prod.fst) ∧
      G.Feasible (selection I.2.2 ys) ∧
      (ys.length : ℝ) ≤ 3 * L / 2 - (L - m G) ^ 2 / (8 * L) := by
  refine ⟨solve_time,?_⟩
  intro I h p hi hp hd h0 hx
  obtain ⟨hl,hm,_⟩ := MAP.Saving.mass_bounds hi hx
  obtain ⟨hn,hk,hf,hb⟩ := solve_budget I h p hi hp hd h0 hx
  refine ⟨hn,hk,hf,?_⟩
  apply MAP.Saving.optimize (Nat.cast_nonneg (m (network I h))) hl hm
  intro a _ ha
  have hc : 4 * (m (network I h) : ℝ) - 3 ≤ 4 * ∑ e, Face.decode I h p e :=
    by linarith only [hm]
  exact (hb a ha).trans (add_le_add_right (mul_le_mul_of_nonneg_left hc (sq_nonneg a)) _)

end MAP.Backend.Saving
