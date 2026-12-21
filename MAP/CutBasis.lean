/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.CutBasisCore
public import MAP.BasicPoint

/-!
# Feasible points with a laminar basis

For unit upper bounds, the independent tight rows are restricted to
the strictly fractional columns. Without upper bounds, they are
restricted to all positive columns. The cost does not increase.
-/

@[expose] public section
namespace MAP.TightRows

open Finset MAP.BasicPoint

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E] [DecidableEq V]
    [DecidableEq E] (G : Network V F E) (k : ℕ) (r : V) (c x : E → ℝ)

theorem exists_basis (hc : ∀ e, 0 ≤ c e) (hx : ∀ e, 0 ≤ x e) (hs : Safe G x k) :
    ∃ y : E → ℝ, (∀ e, 0 ≤ y e) ∧ Safe G y k ∧
      (∑ e, c e * y e) ≤ (∑ e, c e * x e) ∧ HasBasis G y k r (support y) := by
  obtain ⟨y,hy,hf,hcost,hspan⟩ :=
    exists_spanning_nonneg (row G) (rhs G k) c x hc hx ((safe_iff hx).mp hs)
  have hy' := (safe_iff hy).mpr hf
  exact ⟨y,hy,hy',hcost,basis_of_span hy hy' r (support y)
    (fun _ h => mem_support.mp h) hspan⟩

theorem exists_basis_box (hc : ∀ e, 0 ≤ c e) (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1) (hs : Safe G x k) :
    ∃ y : E → ℝ, (∀ e, 0 ≤ y e ∧ y e ≤ 1) ∧ Safe G y k ∧
      (∑ e, c e * y e) ≤ (∑ e, c e * x e) ∧ HasBasis G y k r (fractional y) := by
  obtain ⟨y,hy,hf,hcost,hspan⟩ :=
    exists_box_spanning (row G) (rhs G k) c x hc hx ((safe_iff (fun e => (hx e).1)).mp hs)
  have h0 := fun e => (hy e).1
  have hy' := (safe_iff h0).mpr hf
  exact ⟨y,hy,hy',hcost,basis_of_span h0 hy' r (fractional y)
    (fun _ h => (mem_fractional.mp h).1) hspan⟩

omit [DecidableEq E] in
theorem safe_two : Safe G x 2 ↔ G.CutBounds x := by
  simp only [Safe,capacity,Network.CutBounds,Nat.cast_ofNat]

omit [DecidableEq E] in
/-- The support estimate of Appendix B for the relaxation without
upper bounds. It applies to every feasible nonnegative starting point. -/
theorem exists_sparse (hne : Nonempty V) (hx : ∀ e, 0 ≤ x e) (hs : G.CutBounds x) :
    ∃ y : E → ℝ, (∀ e, 0 ≤ y e) ∧ G.CutBounds y ∧
      (∑ e, y e) ≤ (∑ e, x e) ∧ (support y).card ≤ 2 * Fintype.card V - 3 := by
  classical
  obtain ⟨r⟩ := hne
  obtain ⟨y,hy,hf,hcost,hb⟩ := exists_basis G 2 r (fun _ => 1) x (fun _ => zero_le_one)
    hx ((safe_two G x).mpr hs)
  simp only [one_mul] at hcost
  exact ⟨y,hy,(safe_two G y).mp hf,hcost,hb.bound⟩

end MAP.TightRows
