/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.AttachmentProjection
public import MAP.AttachmentShade
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

/-!
# The comparison theorem for all choices of attachment

The integral certificate is a binary purchase on the full expanded graph.
Its cost is compared with every feasible vector, so the result does not
require attainment of the LP optimum.
-/

@[expose] public section
namespace MAP.Attachment.Expanded
open Finset Reduced

variable {k j : ℕ} {s : ℕ → Choice} {U : Leaves} {T : Colors}

theorem flat_of_small (hk : 2 ≤ k) (h : bill k s U T < 2) :
    ∀ i ≤ 3*k+1, shade k s U T i = U 0 := by
  intro i hi
  by_contra hn
  have hh := two_paid hk s (shade k s U T) ⟨i,hi,by rwa [shade_zero]⟩
  exact h.not_ge (le_trans hh (reduced_price s U T k))

theorem right_of_small (hk : 2 ≤ k) (h : bill k s U T < 2) (hj : j < k) :
    T j 0 2 = U 0 := by
  have hs := flat_of_small hk h
  have hb : shade k s U T (back k s (j+1)) = U 0 := by
    refine hs _ (le_trans (back_le _ _ _) ?_)
    unfold v
    omega
  have hn : shade k s U T (v (j+1+1)) = U 0 := hs _ (by unfold v; omega)
  have ho := single_le_sum (s := range k) (f := fun i => outlet s U T k i)
    (fun a _ => Nat.zero_le _) (mem_range.mpr hj)
  have hi := single_le_sum (s := range (k+1)) (f := fun i => inlet s U T k i)
    (fun a _ => Nat.zero_le _) (mem_range.mpr (by omega : j+1 < k+1))
  have hz : inlet s U T k (j+1) + outlet s U T k j < 2 := by
    have := price_bound s U T k
    omega
  simp only [inlet,outlet,fromSpine,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,hb,hn] at hz
  exact bit_forced hz

theorem internal_of_small (hk : 2 ≤ k) (h : bill k s U T < 2) (hj : j < k) :
    ∀ i, (choice s j).present i → monochrome (U 0) (T j i) := by
  have hs := flat_of_small hk h
  have hu (i : ℕ) (hi : i ≤ k+1) : U i = U 0 := by
    rw [← shade_u s U T hi]
    exact hs _ (by unfold u; omega)
  have hc : center (choice s j) (T j) = U 0 := by
    rw [← shade_v s U T hj]
    exact hs _ (by unfold v; omega)
  refine inside_forced _ _ _ hc (right_of_small hk h hj) ?_
  have hsite : siteBill s U T j < 2 := by
    have := single_le_sum (s := range k) (f := fun i => siteBill s U T i)
      (fun a _ => Nat.zero_le _) (mem_range.mpr hj)
    unfold bill at h
    omega
  have hl : fromSpine U T j = U 0 := by
    unfold fromSpine
    split
    · rfl
    · exact right_of_small hk h (by omega)
  rwa [siteBill,hl,hu (j+1) (by omega),hu (j-1) (by omega)] at hsite

theorem purchased_bounds (hk : 2 ≤ k) (s : ℕ → Choice) :
    Bounds k s (buyF k s) (buyG k s) star (fun j => select (s j)) := by
  intro U T hp
  rw [cut_eq]
  suffices 2 ≤ bill k s U T by exact_mod_cast this
  by_contra! h
  rcases hp with ⟨i,hi,hn⟩ | ⟨j,hj,t,c,ht,hn⟩
  · apply hn
    rw [← shade_u s U T hi]
    exact flat_of_small hk h _ (by unfold u; omega)
  · exact hn (internal_of_small hk h hj t ht c)

theorem purchased_feasible (hk : 2 ≤ k) (s : ℕ → Choice) :
    Feasible k s (buyF k s) (buyG k s) star (fun j => select (s j)) := by
  refine ⟨purchased_bounds hk s,by simp [buyG,mark],?_⟩
  intro j _ t _ c
  rw [weight_eq]
  unfold select star
  split_ifs <;> norm_num

def Binary (f g : ℕ → ℝ) (v : Fin 3 → ℝ) (x : ℕ → Table) : Prop :=
  (∀ i, f i = 0 ∨ f i = 1) ∧ (∀ i, g i = 0 ∨ g i = 1) ∧
  (∀ c, v c = 0 ∨ v c = 1) ∧ (∀ j t c, x j t c = 0 ∨ x j t c = 1)

/-- The same purchase works against all fractional competitors. -/
theorem full (hk : 2 ≤ k) (s : ℕ → Choice) :
    ∃ f g v x, Binary f g v x ∧ Feasible k s f g v x ∧ total k s f g v x = count k s ∧
    ∀ f' g' v' x', Feasible k s f' g' v' x' →
      0 < total k s f' g' v' x' ∧
      total k s f g v x / total k s f' g' v' x' ≤ MAP.Lower.ratio k ∧
      ((H k s ∪ W k s).Nonempty →
        total k s f g v x / total k s f' g' v' x' < MAP.Lower.ratio k) := by
  refine ⟨_,_,_,_,binary k s,purchased_feasible hk s,cost_eq k s,?_⟩
  intro f' g' v' x' hf
  rw [cost_eq]
  exact comparison hk hf

end MAP.Attachment.Expanded
