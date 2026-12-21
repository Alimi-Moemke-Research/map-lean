/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.AttachmentCorners
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The lower bound from every cut of the expanded attachment graph

No projection or local lower bounds need to be supplied. The input
contains the indexed cut inequalities on the graph after modification.
-/

@[expose] public section
namespace MAP.Attachment.Expanded
open Finset MAP.Lower

variable {k : ℕ} {s : ℕ → Choice} {f g : ℕ → ℝ} {v : Fin 3 → ℝ} {x : ℕ → Table}

theorem inside_eq {a : Choice} {X : Table} {m : Color} {t c : Fin 3}
    (ht : a.present t) (hs : separates m t c) :
    inside a X m = degree (X t) c := by
  unfold separates at hs
  unfold inside
  rw [sum_eq_single_of_mem t (mem_univ _),ite_eq_left ht]
  · simp only [val,hs,true_and]
    have hc : c = 0 ∨ c = 1 ∨ c = 2 := by omega
    change X t 0 * (↑(if c ≠ 0 then 1 else 0 : ℕ)) +
      (X t 1 * (↑(if c ≠ 1 then 1 else 0 : ℕ)) +
      (X t 2 * (↑(if c ≠ 2 then 1 else 0 : ℕ)) + 0)) = _
    rcases hc with rfl | rfl | rfl
    · norm_num [degree]
    · change _ = X t 2 + X t 0
      norm_num [add_comm]
    · change _ = X t 0 + X t 1
      norm_num
  · intro r _ hne
    simp [val,hs,hne]

noncomputable def lower (a : Choice) (incoming : Bool) (t c : Fin 3) (q : ℝ) : ℝ :=
  if skip a incoming t c then 0 else if leftTest a incoming t c then 2-q else 1

/-- Each corner inequality follows either from nonnegativity or from
a specific lifted cut of the full modified graph. -/
theorem corner_lower (hr : Feasible k s f g v x) {j : ℕ} (hj : j < k)
    (t c : Fin 3) (ht : (choice s j).present t) :
    lower (choice s j) (decide (j≠0)) t c (f j + g j) ≤ degree (weights v x j t) c := by
  unfold lower
  split
  · exact add_nonneg (hr.2.2 _ hj t ht _) (hr.2.2 _ hj t ht _)
  next hn =>
    let a := choice s j
    let d := decide (j≠0)
    let m := mask a d t c
    let b := leftTest a d t c
    obtain ⟨hit,hex,hsep,l,hne⟩ := test_valid a d t c ht hn
    have hm : j ≠ 0 → m (s j).slot (s j).port = b := by
      intro h
      have hh := hit (decide_eq_true h)
      have ha : a = s j := by simp [a,choice,h]
      change m a.slot a.port = b at hh
      rwa [ha] at hh
    have hp : Proper k s (initial j b) (patch j b m) := by
      refine .inr ⟨j,hj,t,l,ht,?_⟩
      simpa only [patch,initial,ite_true,ite_eq_left (Nat.zero_le j)] using
        (show m t l ≠ b from hne)
    have hc := hr.1 _ _ hp
    rw [patch_cut _ _ _ _ hj hm,inside_eq ht hsep] at hc
    change exits (choice s j) b m = if b then 0 else 1 at hex
    rw [hex] at hc
    change (if b then 2-(f j + g j) else 1) ≤ _
    generalize hb : b = z at hc ⊢
    cases z <;> norm_num [val,bit] at hc ⊢ <;> linarith

theorem not_port (a : Choice) (incoming : Bool) (t c : Fin 3) (q : ℝ) (hne : c ≠ a.port) :
    lower a incoming t c q = 1 := by
  unfold lower skip leftTest
  have hh : a.left → a.port = 1 := by
    cases a <;> simp [Choice.left,Choice.port]
  by_cases hl : a.left
  · simp [hl,Ne.symm hne,show c≠1 by rw [← hh hl]; exact hne]
  · simp [hl,Ne.symm hne]

theorem at_port (a : Choice) (t : Fin 3) (q : ℝ) :
    lower a true t a.port q = demand a q t := by
  have h : a.left → a.port = 1 ∧ a.slot = 0 ∧ ¬a.save := by
    cases a <;> simp [Choice.left,Choice.port,Choice.slot,Choice.save]
  by_cases hl : a.left
  · obtain ⟨hp,hs,hn⟩ := h hl
    simp [lower,skip,leftTest,demand,hl,hp,hs,hn]
  by_cases he : t=a.slot
  · subst t; simp [lower,skip,leftTest,demand,hl]
  · simp [lower,skip,leftTest,demand,hl,he,Ne.symm he]

theorem projection (hk : 2 ≤ k) (hr : Feasible k s f g v x) :
    Rows k s f g v x := by
  refine ⟨caterpillar hr,?_,?_⟩
  · have hh (c : Fin 3) : 1 ≤ degree v c := by
      have hp : (choice s 0).present 0 := by simp [choice,Choice.present]
      simpa [lower,skip,leftTest,weights] using corner_lower hr (by omega : 0 < k) 0 c hp
    exact ⟨hh _,fun c _ => hh c⟩
  intro j hj t ht
  obtain ⟨hj0,hj'⟩ := mem_erase.mp hj
  have h := mem_range.mp hj'
  have he : choice s j = s j := by simp [choice,hj0]
  have hw (c : Fin 3) := corner_lower hr h t c (by rwa [he])
  simp only [he,decide_eq_true hj0,weights,ite_eq_right hj0] at hw
  constructor
  · simpa only [at_port] using hw (s j).port
  intro c hc
  simpa only [not_port _ _ _ _ _ hc] using hw c

theorem comparison (hk : 2 ≤ k) (hr : Feasible k s f g v x) :
    0 < total k s f g v x ∧
    (count k s : ℝ) / total k s f g v x ≤ ratio k ∧
    ((H k s ∪ W k s).Nonempty → (count k s : ℝ) / total k s f g v x < ratio k) :=
  ratio_le hk (projection hk hr)

end MAP.Attachment.Expanded
