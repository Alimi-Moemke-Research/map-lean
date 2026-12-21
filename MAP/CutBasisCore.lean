/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.TightRows
public import MAP.BasicPointCore
public import MAP.LaminarBasis
public import MAP.LaminarCount
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Laminar bases of labelled cuts

The right side of a cut row is the demand less the number of fixed
crossing edges. Trivial shores receive a strictly negative right side,
so no nonnegative point makes their rows tight. Restricting the rows to
positive columns preserves the uncrossing identity.
-/

@[expose] public section
namespace MAP.TightRows

open Finset Cslib.Multigraph Cslib.WeightedCut MAP.BasicPoint

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E] [DecidableEq V]
    [DecidableEq E] (G : Network V F E) (k : ℕ)

noncomputable def rhs (S : Finset V) : ℝ := by
  classical
  exact if IsNonTrivialCut S then (k : ℝ) - (edgeCut G.free S).card else -1

variable {G k} {x : E → ℝ} {S : Finset V}

omit [Fintype F] in
private theorem row_nonneg (hx : ∀ e, 0 ≤ x e) :
    0 ≤ ∑ e, row G S e * x e := by
  rw [row_sum]
  exact sum_nonneg fun e _ => hx e

theorem safe_iff (hx : ∀ e, 0 ≤ x e) :
    Safe G x k ↔ ∀ S, rhs G k S ≤ ∑ e, row G S e * x e := by
  classical
  constructor
  · intro hs S
    unfold rhs
    split
    next h =>
      have he := hs S h
      rw [capacity_eq] at he
      linarith
    next => exact (neg_nonpos.mpr zero_le_one).trans (row_nonneg hx)
  · intro hs S h
    have he := hs S
    rw [rhs,ite_eq_left h] at he
    rw [capacity_eq]
    linarith

theorem family_eq (hx : ∀ e, 0 ≤ x e) :
    family G x k = tight (row G) (rhs G k) x := by
  classical
  ext S
  rw [mem_family,mem_tight,Tight,capacity_eq,rhs]
  by_cases h : IsNonTrivialCut S
  · rw [ite_eq_left h,and_iff_right h]
    constructor <;> intro he <;> linarith
  · rw [ite_eq_right h]
    exact iff_of_false (fun h' => h h'.1) (fun he => by
      have := row_nonneg (G := G) (S := S) hx
      linarith)

def HasBasis (G : Network V F E) (x : E → ℝ) (k : ℕ) (r : V) (A : Finset E) : Prop :=
  ∃ L ⊆ oriented G x k r, Laminar.IsLaminar L ∧
    LinearIndependent ℝ (fun i : ↥L => fun e : ↥A => row G i.val e.val) ∧ L.card = A.card

variable {r : V} {A : Finset E}

theorem basis_of_span (hx : ∀ e, 0 ≤ x e) (hs : Safe G x k) (r : V) (A : Finset E)
    (hp : ∀ e ∈ A, 0 < x e)
    (hspan : Submodule.span ℝ ((fun S => fun e : ↥A => row G S e.val) ''
      (↑(tight (row G) (rhs G k) x) : Set (Finset V))) = ⊤) :
    HasBasis G x k r A := by
  let restrict : (E → ℝ) → ↥A → ℝ := fun f e => f e.val
  have he : (restrict ∘ row G) '' (↑(oriented G x k r) : Set (Finset V)) =
      (restrict ∘ row G) '' (↑(tight (row G) (rhs G k) x) : Set (Finset V)) := by
    rw [Set.image_comp,Set.image_comp,oriented_image,family_eq hx]
  have ht : Submodule.span ℝ ((restrict ∘ row G) ''
      (↑(oriented G x k r) : Set (Finset V))) = ⊤ := by
    rw [he]
    exact hspan
  have huncross := uncross_on hx hs r (Subtype.val : ↥A → E) (fun e => hp _ e.property)
  obtain ⟨L,hL,hl,hi,hc⟩ := Laminar.exists_basis ht
    (fun S hS T hT hn _ _ => huncross S hS T hT hn)
  exact ⟨L,hL,hl,hi,hc.trans (Fintype.card_coe A)⟩

theorem HasBasis.bound (hb : HasBasis G x k r A) :
    A.card ≤ 2 * Fintype.card V - 3 := by
  obtain ⟨L,hL,hl,_,hc⟩ := hb
  have hs : ∀ S ∈ L, S ⊆ univ.erase r := by
    intro S hS v hv
    have hr := ((mem_oriented G x k).mp (hL hS)).2
    exact mem_erase.mpr ⟨fun h => hr (h ▸ hv),mem_univ _⟩
  have hn : ∀ S ∈ L, S.Nonempty :=
    fun S hS => ((mem_oriented G x k).mp (hL hS)).1.1.1
  have hle := Laminar.card_bound hl hs hn
  rw [hc,card_erase_of_mem (mem_univ _),card_univ] at hle
  omega

theorem HasBasis.of_fractional (hb : HasBasis G x k r (fractional x))
    (h : ∀ e, x e < 1) : HasBasis G x k r (support x) := by
  have he : fractional x = support x := by
    ext e
    rw [mem_fractional,mem_support,and_iff_left (h e)]
  rwa [he] at hb

end MAP.TightRows
