/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Sparse coupling of finite measures

For each common boundary type, match positive masses by repeatedly
subtracting their minimum. Every step exhausts at least one support point.
The marginal identities hold for arbitrary real-valued test functions.
-/

@[expose] public section
namespace MAP.Weighted
open Finset

variable {I J K : Type} {s : Finset I} {t : Finset J} {μ : I → ℝ} {ν : J → ℝ}
    {x : I → K} {y : J → K}

/-- The two pushforward measures on the set of types agree. -/
def Balanced (s : Finset I) (μ : I → ℝ) (x : I → K)
    (t : Finset J) (ν : J → ℝ) (y : J → K) : Prop :=
  ∀ f : K → ℝ, (∑ i ∈ s, μ i * f (x i)) = ∑ j ∈ t, ν j * f (y j)

theorem Balanced.symm (h : Balanced s μ x t ν y) : Balanced t ν y s μ x :=
  fun f => (h f).symm

private theorem matching (h : Balanced s μ x t ν y)
    (hp : ∀ i ∈ s, 0 < μ i) {i : I} (hi : i ∈ s) : ∃ j ∈ t, x i = y j := by
  classical
  by_contra hn
  have hpos : 0 < ∑ k ∈ s, μ k * (if x i = x k then 1 else 0) := by
    refine sum_pos' (fun k hk => ?_) ⟨i,hi,by simpa using hp i hi⟩
    split
    · simpa using (hp k hk).le
    · simp
  rw [h (fun u => if x i = u then 1 else 0)] at hpos
  have hz : (∑ j ∈ t, ν j * (if x i = y j then 1 else 0)) = 0 := by
    apply sum_eq_zero
    intro j hj
    have hne : x i ≠ y j := fun he => hn ⟨j,hj,he⟩
    simp [hne]
  exact (ne_of_gt hpos) hz

private theorem subtract_mass (hp : ∀ i ∈ s, 0 < μ i) {i : I} (hi : i ∈ s)
    (d : ℝ) (hd : d ≤ μ i) :
    ∃ (s' : Finset I) (μ' : I → ℝ), s' ⊆ s ∧ (d = μ i → i ∉ s') ∧
      (∀ k ∈ s', 0 < μ' k) ∧
      ∀ f : I → ℝ, d * f i + ∑ k ∈ s', μ' k * f k = ∑ k ∈ s, μ k * f k := by
  classical
  by_cases he : d = μ i
  · subst d
    exact ⟨s.erase i,μ,erase_subset _ _,fun _ => notMem_erase _ _,
      fun k hk => hp k (mem_erase.mp hk).2,fun f => add_sum_erase _ (fun k => μ k * f k) hi⟩
  let μ' := fun k => if k = i then μ i - d else μ k
  refine ⟨s,μ',Subset.rfl,fun h => (he h).elim,?_,?_⟩
  · intro k hk
    by_cases h : k = i
    · simpa [μ',h] using sub_pos.mpr (lt_of_le_of_ne hd he)
    · simpa [μ',h] using hp k hk
  · intro f
    have heq : (∑ k ∈ s.erase i, μ' k * f k) = ∑ k ∈ s.erase i, μ k * f k := by
      exact sum_congr rfl fun k hk => by simp [μ',(mem_erase.mp hk).1]
    rw [← add_sum_erase _ (fun k => μ' k * f k) hi,heq,
      ← add_sum_erase _ (fun k => μ k * f k) hi]
    simp only [μ',ite_true]
    ring

private theorem add_mass {A : Type} [DecidableEq A] (u : Finset A) {z : A} (hz : z ∉ u)
    (m : A → ℝ) (d : ℝ) (f : A → ℝ) :
    (∑ a ∈ insert z u, (if a = z then d else m a) * f a) =
      d * f z + ∑ a ∈ u, m a * f a := by
  rw [sum_insert hz,ite_eq_left rfl]
  congr 1
  apply sum_congr rfl
  intro a ha
  have hne : a ≠ z := fun he => hz (he ▸ ha)
  rw [ite_eq_right hne]

/-- A coupling supported on pairs of equal type, preserving both measures
and with cardinality at most the sum of the input support sizes. -/
theorem sparse_coupling (h : Balanced s μ x t ν y)
    (hp : ∀ i ∈ s, 0 < μ i) (hq : ∀ j ∈ t, 0 < ν j) :
    ∃ (u : Finset (I × J)) (m : I × J → ℝ),
      u.card ≤ s.card + t.card ∧
      (∀ z ∈ u, z.1 ∈ s ∧ z.2 ∈ t ∧ 0 < m z ∧ x z.1 = y z.2) ∧
      (∀ f : I → ℝ, (∑ z ∈ u, m z * f z.1) = ∑ i ∈ s, μ i * f i) ∧
      (∀ g : J → ℝ, (∑ z ∈ u, m z * g z.2) = ∑ j ∈ t, ν j * g j) := by
  classical
  induction hnsize : s.card + t.card using Nat.strong_induction_on generalizing s t μ ν with
  | ind n ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨i,hi⟩ := hs
      obtain ⟨j,hj,hij⟩ := matching h hp hi
      let d := min (μ i) (ν j)
      have hd : 0 < d := lt_min (hp i hi) (hq j hj)
      obtain ⟨s',μ',hsub,he,hp',hl⟩ := subtract_mass hp hi d (min_le_left _ _)
      obtain ⟨t',ν',htsub,he',hq',hr⟩ := subtract_mass hq hj d (min_le_right _ _)
      have hdel : i ∉ s' ∨ j ∉ t' := (min_choice (μ i) (ν j)).imp he he'
      have hlt : s'.card + t'.card < n := by
        have hcs := card_le_card hsub
        have hct := card_le_card htsub
        rcases hdel with hdel | hdel
        · have := card_lt_card ((ssubset_iff_of_subset hsub).mpr ⟨i,hi,hdel⟩)
          omega
        · have := card_lt_card ((ssubset_iff_of_subset htsub).mpr ⟨j,hj,hdel⟩)
          omega
      have h' : Balanced s' μ' x t' ν' y := by
        intro f
        have h1 := hl (fun k => f (x k))
        have h2 := hr (fun k => f (y k))
        rw [hij,h f] at h1
        exact add_left_cancel (h1.trans h2.symm)
      obtain ⟨u,m,hcard,hu,hμ,hν⟩ := ih _ hlt h' hp' hq' rfl
      have hn : (i,j) ∉ u := by
        intro hz
        obtain ⟨his,hjt,_⟩ := hu (i,j) hz
        exact hdel.elim (fun h => h his) (fun h => h hjt)
      refine ⟨insert (i,j) u,fun z => if z = (i,j) then d else m z,?_,?_,?_,?_⟩
      · rw [card_insert_of_notMem hn]
        omega
      · intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact ⟨hi,hj,by simpa using hd,hij⟩
        · obtain ⟨hz1,hz2,hm,hxy⟩ := hu z hz
          have hne : z ≠ (i,j) := fun he => hn (he ▸ hz)
          exact ⟨hsub hz1,htsub hz2,by simpa [hne] using hm,hxy⟩
      · intro f
        rw [add_mass u hn m d (fun z => f z.1),hμ,hl]
      · intro g
        rw [add_mass u hn m d (fun z => g z.2),hν,hr]
    · have ht : ¬ t.Nonempty := by
        rintro ⟨j,hj⟩
        obtain ⟨i,hi,_⟩ := matching h.symm hq hj
        exact hs ⟨i,hi⟩
      refine ⟨∅,fun _ => 0,?_⟩
      simp [not_nonempty_iff_eq_empty.mp hs,not_nonempty_iff_eq_empty.mp ht]

end MAP.Weighted
