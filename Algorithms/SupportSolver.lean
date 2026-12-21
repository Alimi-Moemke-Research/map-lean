/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FastSolver
public import StrictDecode
public import MAP.PositiveSupport
public import SavingWeights
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Tactic.Linarith

/-!
# Polynomial-time augmentation on the positive support

Restrict the paid table to rows with positive numerators. The solver
returns keys in the original numbering. Its integer bound holds for every
feasible vector supported on the retained rows.
-/

@[expose] public section
namespace MAP.Backend.Support

open Finset MAP.BasicPoint Turing.MultiTapeTM

/-- Replace the paid table, preserving the vertex names and free labels. -/
def subtable (I : Input) (t : Table) : Input := (I.1,I.2.1,t)

variable (I : Input) (h : Valid I) (t : Table) (ht : t.Sublist I.2.2)
    (P : Finset (Entry I.2.2)) (hP : ∀ a : Entry I.2.2, a ∈ P ↔ a.val ∈ t)

include h ht in
theorem subtable_valid : Valid (subtable I t) :=
  ⟨h.1,h.2.1.sublist (ht.map _),fun e he => h.2.2 e (ht.subset he)⟩

/-- The subtable and the restricted network use the same labels. -/
def subtableEquiv : ↥P ≃ Entry t where
  toFun a := ⟨a.val.val,(hP a.val).mp a.property⟩
  invFun b := ⟨⟨b.val,ht.subset b.property⟩,(hP _).mpr b.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

include h in
private theorem selection_subtable (ys : List ℕ) (hk : ∀ k ∈ ys, k ∈ t.map Prod.fst) :
    ((selection t ys).map (subtableEquiv I t ht P hP).symm.toEmbedding).map
      (Network.paidInclusion P) = selection I.2.2 ys := by
  ext e
  rw [mem_map,mem_selection]
  constructor
  · rintro ⟨a,ha,rfl⟩
    rw [mem_map_equiv,Equiv.symm_symm,mem_selection] at ha
    exact ha
  intro he
  obtain ⟨b,hb⟩ := mem_keys_iff.mp (hk _ he)
  let a := (subtableEquiv I t ht P hP).symm b
  refine ⟨a,mem_map.mpr ⟨b,(mem_selection _ _).mpr (hb.symm ▸ he),rfl⟩,?_⟩
  exact key_injective h.2 hb

include h ht hP in
/-- A single output for all boxed vectors supported on the retained rows. -/
theorem subtable_spec (hi : (network I h).IsInstance) (hp : (network I h).Feasible P) :
    let ys := solveFast (subtable I t)
    ys.Nodup ∧ (∀ k ∈ ys, k ∈ I.2.2.map Prod.fst) ∧ selection I.2.2 ys ⊆ P ∧
      (network I h).Feasible (selection I.2.2 ys) ∧
      ∀ x : Entry I.2.2 → ℝ, (network I h).LPFeasible x → support x ⊆ P →
        ys.length ≤ (3 * ⌊∑ e, x e⌋₊ - 1) / 2 := by
  let J := subtable I t
  let hj : Valid J := subtable_valid I h t ht
  let G := (network I h).restrictPaid P
  let v : Vtx I ≃ Vtx J := Equiv.refl _
  let f : Entry I.2.1 ≃ Entry J.2.1 := Equiv.refl _
  let e : ↥P ≃ Entry J.2.2 := subtableEquiv I t ht P hP
  have hf (a) : (network J hj).free (f a) = (G.free a).map v := rfl
  have he (a) : (network J hj).paid (e a) = (G.paid a).map v := rfl
  have hg : G.IsInstance := (network I h).restrictPaid_instance P hi hp
  have hi' := network_instance v f e hf he hg
  obtain ⟨hn,hk,hout,hbound⟩ := fast_polytime.2 J hj hi'
  let Q := (selection J.2.2 (solveFast J)).map e.symm.toEmbedding
  have hQ : Q.map (Network.paidInclusion P) = selection I.2.2 (solveFast J) :=
    selection_subtable I h t ht P hP _ hk
  refine ⟨hn,fun k hky => (ht.map Prod.fst).subset (hk k hky),
    hQ ▸ Network.paidInclusion_subset P Q,?_,?_⟩
  · rw [← hQ,← Network.restrictPaid_feasible]
    exact decode_feasible v f e hf he hout
  intro x hx hs
  have hx' := (network I h).restrictPaid_lpFeasible P hx hs
  have hb := hbound _ (encode_lpFeasible v f e hf he hx')
  rw [Equiv.sum_comp e.symm (fun a => x a.val),
    Network.restrictPaid_total P (fun a => (hx.1 a).1) hs] at hb
  exact hb

/-- Keep each paid row precisely when its numerator is positive. -/
def positive (I : Input) (p : Face.Point) : Table :=
  I.2.2.filter fun r => decide (0 < WCut.lookupW (Saving.weights I.2.2 p) r.1)

def solve (z : Input × Face.Point) : List ℕ :=
  solveFast (subtable z.1 (positive z.1 z.2))

@[fun_prop] theorem positive_polytime :
    ComputableInPolyTime (fun z : Input × Face.Point => positive z.1 z.2)
      (encProd encInput Face.encPoint) encTable := by
  unfold positive
  apply ComputableInPolyTime.filterWithInput (encA := encRow) <;> fun_prop

@[fun_prop] theorem solve_polytime :
    ComputableInPolyTime solve (encProd encInput Face.encPoint) encNames := by
  have hi := ComputableInPolyTime.fst encInput Face.encPoint
  exact solveFast_polytime.comp (hi.fst'.prod (hi.snd'.fst'.prod positive_polytime))

theorem mem_positive (p : Face.Point) (hp : p.1.length = I.2.2.length) (hd : 0 < p.2)
    (hx : (network I h).LPFeasible (Face.decode I h p)) (e : Entry I.2.2) :
    e ∈ support (Face.decode I h p) ↔ e.val ∈ positive I p := by
  have he := Saving.value_decode I h p hp hd (fun d => (hx.1 d).1)
  have hd' : (0 : ℝ) < p.2 := by exact_mod_cast hd
  rw [mem_support,← he,Saving.value,div_pos_iff_of_pos_right hd']
  simp [positive,e.property]

/-- Every returned key is a distinct original paid key with positive
weight in the supplied feasible vector. -/
theorem positive_support_polytime :
    ComputableInPolyTime solve (encProd encInput Face.encPoint) encNames ∧
    ∀ (I : Input) (h : Valid I) (p : Face.Point), (network I h).IsInstance →
      p.1.length = I.2.2.length → 0 < p.2 → (network I h).LPFeasible (Face.decode I h p) →
      let G := network I h
      let x := Face.decode I h p
      let ys := solve (I,p)
      ys.Nodup ∧ (∀ k ∈ ys, k ∈ I.2.2.map Prod.fst) ∧ selection I.2.2 ys ⊆ support x ∧
        G.Feasible (selection I.2.2 ys) ∧ 2 * (ys.length : ℝ) ≤ 3 * ∑ e, x e := by
  refine ⟨solve_polytime,?_⟩
  intro I h p hi hp hd hx
  let x := Face.decode I h p
  obtain ⟨hn,hk,hs,hf,hb⟩ :=
    subtable_spec I h (positive I p) List.filter_sublist (support x)
      (mem_positive I h p hp hd hx) hi ((network I h).support_feasible hx)
  refine ⟨hn,hk,hs,hf,?_⟩
  have hc : (solve (I,p)).length ≤ (3 * ⌊∑ e, x e⌋₊ - 1) / 2 := hb x hx Subset.rfl
  have hnat : 2 * (solve (I,p)).length ≤ 3 * ⌊∑ e, x e⌋₊ := by omega
  have hreal : 2 * ((solve (I,p)).length : ℝ) ≤ 3 * (⌊∑ e, x e⌋₊ : ℝ) := by
    exact_mod_cast hnat
  have hpos : 0 ≤ ∑ e, x e := sum_nonneg fun e _ => (hx.1 e).1
  exact hreal.trans (by linarith only [Nat.floor_le hpos])

end MAP.Backend.Support
