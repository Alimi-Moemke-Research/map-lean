/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WeightTable
public import FaceDecode
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-!
# Comparing paid weights in the saving step

The numerators of a feasible point are nonnegative. They have a common
denominator, so comparison of paid weights only requires the integer table.
-/

@[expose] public section
namespace MAP.Backend.Saving

open Turing.MultiTapeTM

def weights (t : Table) (p : Face.Point) : WCut.Weights :=
  (t.zip p.1).map fun ez => (ez.1.1,ez.2.toNat)

@[fun_prop] theorem weights_polytime :
    ComputableInPolyTime (fun x : Table × Face.Point => weights x.1 x.2)
      (encProd encTable Face.encPoint) WCut.encWeights := by
  unfold weights
  fun_prop

noncomputable def value (w : WCut.Weights) (d : ℕ) {t : Table} (e : Entry t) : ℝ :=
  (WCut.lookupW w e.val.1 : ℝ) / d

theorem value_nonneg (w : WCut.Weights) (d : ℕ) {t : Table} (e : Entry t) :
    0 ≤ value w d e := by
  unfold value
  positivity

theorem value_mono (w : WCut.Weights) (d : ℕ) {t : Table} {e f : Entry t}
    (h : WCut.lookupW w e.val.1 ≤ WCut.lookupW w f.val.1) :
    value w d e ≤ value w d f :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg _)

/-- The unique row with the requested key holds its corresponding numerator. -/
theorem lookupW_weights {vs : List ℕ} (t : Table) (h : ValidTable vs t)
    (p : Face.Point) (hp : p.1.length = t.length) (i : Fin t.length) :
    WCut.lookupW (weights t p) (Face.indexEquiv t h i).val.1 =
      (p.1.getD i.val 0).toNat := by
  let row (j : Fin t.length) :=
    ((Face.indexEquiv t h j).val.1,(p.1.getD j.val 0).toNat)
  have he : weights t p = List.ofFn row := by
    apply List.ext_getElem
    · simp [weights,hp]
    intro j hj _
    have hj' : j < p.1.length := by simpa [weights,hp] using hj
    simp [weights,row,Face.indexEquiv_get,List.getD,hj']
  rw [WCut.lookupW,he]
  let L := ((List.ofFn row).filter fun z => decide (z.1 = (row i).1)).map Prod.snd
  have hm : (row i).2 ∈ L := List.mem_map.mpr ⟨row i,
    List.mem_filter.mpr ⟨List.mem_ofFn.mpr ⟨i,rfl⟩,decide_eq_true rfl⟩,rfl⟩
  have hu (z : ℕ) (hz : z ∈ L) : z = (row i).2 := by
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz
    obtain ⟨hr,hk⟩ := List.mem_filter.mp hr
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hr
    have hij : j = i := (Face.indexEquiv t h).injective (key_injective h (of_decide_eq_true hk))
    rw [hij]
  change L.headD 0 = (row i).2
  generalize L = xs at *
  cases xs with
  | nil => contradiction
  | cons _ _ => exact hu _ List.mem_cons_self

theorem value_decode (I : Input) (h : Valid I) (p : Face.Point)
    (hp : p.1.length = I.2.2.length) (hd : 0 < p.2)
    (h0 : ∀ e, 0 ≤ Face.decode I h p e) :
    value (t := I.2.2) (weights I.2.2 p) p.2 = Face.decode I h p := by
  funext e
  obtain ⟨i,rfl⟩ := (Face.indexEquiv I.2.2 h.2).surjective e
  have hn := h0 (Face.indexEquiv I.2.2 h.2 i)
  have hd' : (0 : ℝ) < p.2 := by positivity
  rw [Face.decode_get,le_div_iff₀ hd',zero_mul] at hn
  have hz : 0 ≤ p.1.getD i.val 0 := by exact_mod_cast hn
  rw [value,lookupW_weights _ h.2 p hp,Face.decode_get,← Int.cast_natCast,Int.toNat_of_nonneg hz]

end MAP.Backend.Saving
