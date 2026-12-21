/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WeightedData

/-!
# The pendant pair of a maximum adjacency order

Keep the chosen vertices in reverse order. For a cut separating the
latest vertex from a candidate, the crossing edges already inside the
order pay for the candidate's attachment to its own side. At the final
step this bounds the entire weight incident to the last vertex.
-/

@[expose] public section
namespace MAP.Backend.WCut

/-- Weight of the crossing edges with both endpoints already chosen. -/
def inside (es : List WEdge) (P : List ℕ) (S : Finset ℕ) : ℕ :=
  (es.map fun e => if e.2.1 ∈ P ∧ e.2.2 ∈ P ∧ ¬ (e.2.1 ∈ S ↔ e.2.2 ∈ S)
    then e.1 else 0).sum

def Invariant (es : List WEdge) (vs P : List ℕ) : Prop :=
  ∀ S : Finset ℕ, ∀ v ∈ vs, v ∉ P → ∀ u ∈ P.take 1, ¬ (u ∈ S ↔ v ∈ S) →
    attach es (P.filter fun i => decide (i ∈ S ↔ v ∈ S)) v ≤ inside es P S

variable {es : List WEdge} {vs P : List ℕ} {x : ℕ}

private theorem rows_le {f g : WEdge → ℕ} (h : ∀ e ∈ es, f e ≤ g e) :
    (es.map f).sum ≤ (es.map g).sum := by
  induction es with
  | nil => exact le_rfl
  | cons e es ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h e List.mem_cons_self) (ih fun a ha => h a (List.mem_cons_of_mem _ ha))

private theorem inside_mono (es : List WEdge) (P : List ℕ) (S : Finset ℕ) (x : ℕ) :
    inside es P S ≤ inside es (x::P) S := by
  apply rows_le
  intro e _
  simp only [List.mem_cons]
  grind

private theorem inside_le (es : List WEdge) (P : List ℕ) (S : Finset ℕ) :
    inside es P S ≤ capacity es S := by
  apply rows_le
  intro e _
  grind

private theorem attach_filter_le (es : List WEdge) (P : List ℕ) (S : Finset ℕ) (x : ℕ) :
    attach es (P.filter fun i => decide (i ∈ S ↔ x ∈ S)) x ≤ attach es P x := by
  apply rows_le
  intro e _
  simp only [List.mem_filter]
  grind

/-- When adding x, its attachment to the opposite side becomes internal
crossing weight. This accounts for each row, including parallel copies. -/
private theorem inside_step (es : List WEdge) (S : Finset ℕ) (hx : x ∉ P) :
    attach es P x + inside es P S ≤
      attach es (P.filter fun i => decide (i ∈ S ↔ x ∈ S)) x + inside es (x::P) S := by
  unfold attach inside
  rw [← List.sum_map_add,← List.sum_map_add]
  apply rows_le
  intro e _
  simp only [List.mem_cons,List.mem_filter,decide_eq_true_eq]
  grind

private theorem Invariant.attach_le (ih : Invariant es vs P) (S : Finset ℕ)
    (hx : x ∈ vs) (hxp : x ∉ P) {u : ℕ} (hu : u ∈ P.take 1)
    (hS : ¬ (u ∈ S ↔ x ∈ S)) :
    attach es P x ≤ inside es (x::P) S := by
  have := ih S x hx hxp u hu hS
  have := inside_step es S hxp
  omega

theorem Invariant.nil (es : List WEdge) (vs : List ℕ) : Invariant es vs [] := by
  intro S v hv hvp u hu
  simp at hu

theorem Invariant.cons (ih : Invariant es vs P) (hx : x ∈ vs) (hxp : x ∉ P)
    (hg : ∀ y ∈ vs, y ∉ P → attach es P y ≤ attach es P x) :
    Invariant es vs (x::P) := by
  intro S v hv hvp z hz hS
  have hz' : z = x := by simpa using hz
  subst z
  have hvo : v ∉ P := fun h => hvp (List.mem_cons_of_mem x h)
  rw [List.filter_cons_of_neg (by simpa using hS)]
  cases P with
  | nil =>
    simp only [List.filter_nil]
    have hzero : attach es [] v = 0 := by simp [attach]
    rw [hzero]
    exact Nat.zero_le _
  | cons u P =>
    have hu : u ∈ (u::P).take 1 := by simp
    by_cases hus : u ∈ S ↔ x ∈ S
    · exact (ih S v hv hvo u hu (fun h => hS (hus.symm.trans h))).trans
        (inside_mono es _ S x)
    · exact (attach_filter_le es _ S v).trans
        ((hg v hv hvo).trans (ih.attach_le S hx hxp hu hus))

private theorem singleton_le_attach (hw : WellFormed (vs,es)) (hc : vs ⊆ x::P) :
    capacity es {x} ≤ attach es P x := by
  apply rows_le
  intro e he
  have ha := hc (hw e he).1
  have hb := hc (hw e he).2
  simp only [Finset.mem_singleton,List.mem_cons] at ha hb ⊢
  grind

/-- The singleton of the final vertex minimizes capacity among all cuts
that separate the last two vertices of the order. -/
theorem Invariant.pendant {t s : ℕ} {rest : List ℕ} (ih : Invariant es vs (s::rest))
    (hw : WellFormed (vs,es)) (ht : t ∈ vs) (htp : t ∉ s::rest)
    (hc : vs ⊆ t::s::rest) (S : Finset ℕ) (hS : ¬ (t ∈ S ↔ s ∈ S)) :
    capacity es {t} ≤ capacity es S := by
  have hu : s ∈ (s::rest).take 1 := by simp
  exact (singleton_le_attach hw hc).trans
    ((ih.attach_le S ht htp hu (fun h => hS h.symm)).trans (inside_le _ _ _))

end MAP.Backend.WCut
