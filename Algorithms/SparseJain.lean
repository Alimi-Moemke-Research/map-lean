/- SPDX-License-Identifier: Apache-2.0 -/
module

public import JainSolver
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Unit-cost rounding and projection of optional labels

The auxiliary instance gives each original optional label one or two
separately purchasable copies. A purchase projects to a single original
label even if both copies were selected.
-/

@[expose] public section
namespace MAP.Backend.Thin

open Finset Cslib.Multigraph Cslib.WeightedCut Turing.MultiTapeTM

def unitJain (I : Input) (k : ℕ) (p : Face.Point) : List ℕ :=
  Face.jain (((I,k),I.2.2.map fun _ => 1),p)

@[fun_prop] theorem unitJain_polytime :
    ComputableInPolyTime (fun z : (Input × ℕ) × Face.Point => unitJain z.1.1 z.1.2 z.2)
      (encProd (encProd encInput encNat) Face.encPoint) encNames := by
  have a := ComputableInPolyTime.fst (encProd encInput encNat) Face.encPoint
  have b := ComputableInPolyTime.snd (encProd encInput encNat) Face.encPoint
  have c : ComputableInPolyTime
      (fun z : (Input × ℕ) × Face.Point => z.1.1.2.2.map fun _ => (1 : ℤ))
      (encProd (encProd encInput encNat) Face.encPoint) Face.encVec := by fun_prop
  exact Face.jain_polytime.1.comp ((a.prod c).prod b)

theorem unitJain_spec (I : Input) (h : Valid I) (k : ℕ) (p : Face.Point)
    (hp : Face.Allowed I h k p) :
    let Q := selection I.2.2 (unitJain I k p)
    (∀ e ∈ Q, 0 < Face.decode I h p e) ∧
    (Q.card : ℝ) ≤ 2 * ∑ e, Face.decode I h p e ∧
    ∀ S, IsNonTrivialCut S →
      k ≤ (edgeCut (network I h).free S).card + (edgeCut (network I h).paid S ∩ Q).card := by
  obtain ⟨_,_,hq,hcost,hcut⟩ :=
    Face.jain_polytime.2 I h k (I.2.2.map fun _ => 1) p (by simp) (by simp) hp
  refine ⟨hq,?_,hcut⟩
  simpa only [unitJain,Face.unit_prices,one_mul,sum_const,nsmul_eq_mul,mul_one] using hcost

section Projection

variable {E A : Type} [Fintype E] [Fintype A] [DecidableEq E] (π : A → E) (d : ℕ)

/-- Restricting the copy count to a set of original labels commutes with
summing a function of the original label. -/
theorem projection_sum {R : Type} [AddCommMonoid R]
    (hs : ∀ g : E → R, (∑ i, g (π i)) = d • ∑ e, g e)
    (L : Finset A) (S : Finset E) (hL : ∀ i, i ∈ L ↔ π i ∈ S) (x : E → R) :
    (∑ i ∈ L, x (π i)) = d • ∑ e ∈ S, x e := by
  have he : L = univ.filter (fun i => π i ∈ S) := by ext; simp [hL]
  rw [he,sum_filter,hs (fun e => if e ∈ S then x e else 0),← sum_filter]
  simp

/-- Across a cut, projecting selected copies and granting full capacity to
each projected label preserves at least the number of copies purchased. -/
theorem projection_card [DecidableEq A]
    (hs : ∀ g : E → ℕ, (∑ i, g (π i)) = d • ∑ e, g e)
    (L : Finset A) (S : Finset E) (hL : ∀ i, i ∈ L ↔ π i ∈ S) (Q : Finset A) :
    (L ∩ Q).card ≤ d * (S ∩ Q.image π).card := by
  let B := S ∩ Q.image π
  let U := univ.filter (fun i => π i ∈ B)
  have he := projection_sum π d hs U B (by intro i; simp [U]) (fun _ => 1)
  have hc : U.card = d * B.card := by simpa [smul_eq_mul] using he
  rw [← hc]
  apply card_le_card
  intro i hi
  obtain ⟨hl,hq⟩ := mem_inter.mp hi
  exact mem_filter.mpr ⟨mem_univ _,mem_inter.mpr ⟨(hL i).mp hl,mem_image_of_mem _ hq⟩⟩

end Projection

section Residual

variable (J : Input) (h : Valid J) (p : Face.Point) {E : Type} [Fintype E] [DecidableEq E]
    (π : Entry J.2.2 → E) (ends : E → Sym2 (Vtx J)) (x : E → ℝ) (m : ℕ)
    (he : ∀ i, (network J h).paid i = ends (π i))
    (hx : ∀ i, Face.decode J h p i = x (π i))
    (hsum : ∀ g : E → ℝ, (∑ i, g (π i)) = m • ∑ e, g e)

omit [DecidableEq E] in
include he in
private theorem mem_copy_cut (S : Finset (Vtx J)) (i : Entry J.2.2) :
    i ∈ edgeCut (network J h).paid S ↔ π i ∈ edgeCut ends S := by
  simp only [mem_edgeCut,he]

omit [DecidableEq E] in
include hx hsum in
theorem dup_sum :
    (∑ i, Face.decode J h p i) = (m : ℝ) * ∑ e, x e := by
  simp only [hx,hsum x,nsmul_eq_mul]

include he hx hsum in
theorem dup_cut (S : Finset (Vtx J)) :
    (∑ i ∈ edgeCut (network J h).paid S, Face.decode J h p i) = (m : ℝ) *
      ∑ e ∈ edgeCut ends S, x e := by
  simp only [hx]
  rw [projection_sum π m hsum _ _ (mem_copy_cut J h π ends he S) x,nsmul_eq_mul]

include he hx hsum in
/-- Each auxiliary paid label has the same endpoints and fractional value as
its original label. Rounding the auxiliary instance and projecting back thus
gives a supported supplement at a cost of at most twice the copied mass. -/
theorem project_jain (hcount : ∀ g : E → ℕ, (∑ i, g (π i)) = m • ∑ e, g e)
    (k : ℕ) (hp : p.1.length = J.2.2.length) (hd : 0 < p.2)
    (hb : ∀ e, 0 ≤ x e ∧ x e ≤ 1)
    (hs : ∀ S, IsNonTrivialCut S →
      (k : ℝ) ≤ ((edgeCut (network J h).free S).card : ℝ) + m * ∑ e ∈ edgeCut ends S, x e) :
    let P := (selection J.2.2 (unitJain J k p)).image π
    (∀ e ∈ P, 0 < x e) ∧ (P.card : ℝ) ≤ 2 * m * (∑ e, x e) ∧
    ∀ S, IsNonTrivialCut S →
      k ≤ (edgeCut (network J h).free S).card + m * (edgeCut ends S ∩ P).card := by
  have ha : Face.Allowed J h k p := by
    refine ⟨hp,hd,fun i => by rw [hx]; exact hb _,?_⟩
    intro S hS
    unfold MAP.TightRows.capacity
    rw [dup_cut J h p π ends x m he hx hsum S]
    exact hs S hS
  obtain ⟨hQ,hcost,hcut⟩ := unitJain_spec J h k p ha
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    rw [← hx]
    exact hQ i hi
  · rw [dup_sum J h p π x m hx hsum] at hcost
    rw [mul_assoc]
    exact (Nat.cast_le.mpr card_image_le).trans hcost
  · intro S hS
    exact (hcut S hS).trans (Nat.add_le_add_left
      (projection_card π m hcount _ _ (mem_copy_cut J h π ends he S) _) _)

end Residual

end MAP.Backend.Thin
