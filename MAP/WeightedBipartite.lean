/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Two sides from the absence of odd cycles

A repeated vertex lets us split a walk into a shorter walk and a nonempty
closed walk. Thus the absence of odd cycles forces every closed walk to
have even length. Use walk parity from one root in each component.
-/

@[expose] public section
namespace MAP.Weighted

open SimpleGraph SimpleGraph.Walk

variable {V : Type} {G : SimpleGraph V}

private theorem shorten {a b : V} (p : G.Walk a b) (hp : ¬ p.IsPath) :
    ∃ (v : V) (w : G.Walk v v) (q : G.Walk a b),
      0 < w.length ∧ p.length = w.length + q.length := by
  induction p with
  | nil => simp at hp
  | @cons a b c e p ih =>
    by_cases ha : a ∈ p.support
    · obtain ⟨q,r,he⟩ := mem_support_iff_exists_append.mp ha
      refine ⟨a,cons e q,r,by simp,?_⟩
      rw [he,length_cons,length_append,length_cons]
      omega
    · obtain ⟨v,w,q,hw,hh⟩ := ih (fun h => hp ((cons_isPath_iff e p).mpr ⟨h,ha⟩))
      exact ⟨v,w,cons e q,hw,by rw [length_cons,length_cons,hh,add_assoc]⟩

private theorem even_walk
    (h : ∀ (v : V) (w : G.Walk v v), w.IsCycle → Even w.length)
    (v : V) (w : G.Walk v v) : Even w.length := by
  cases w with
  | nil => simp
  | @cons a b _ e p =>
    by_cases hp : p.IsPath
    · by_cases h3 : 3 ≤ (cons e p).length
      · exact h _ _ (isCycle_iff_isPath_tail_and_le_length.mpr ⟨by simpa using hp,h3⟩)
      · have hpos : p.length ≠ 0 := fun h0 => e.ne' (eq_of_length_eq_zero h0)
        rw [length_cons] at h3
        rw [length_cons,Nat.even_iff]
        omega
    · obtain ⟨u,c,q,hc,he⟩ := shorten p hp
      have hclosed := even_walk h u c
      have hrest := even_walk h _ (cons e q)
      rw [length_cons,he,add_assoc]
      exact hclosed.add hrest
termination_by w.length
decreasing_by
  all_goals
    have heq : HEq w (cons e p) := by assumption
    rw [eq_of_heq heq]
    simp only [length_cons]
    omega

theorem twoSides (G : SimpleGraph V)
    (h : ∀ (v : V) (w : G.Walk v v), w.IsCycle → Even w.length) :
    ∃ f : V → Bool, ∀ {a b}, G.Adj a b → f a ≠ f b := by
  classical
  have rep (K : G.ConnectedComponent) : ∃ v, G.connectedComponentMk v = K :=
    ⟨K.out,K.out_eq⟩
  choose r hr using rep
  let root (v) := r (G.connectedComponentMk v)
  have he (v) : G.Reachable v (root v) := ConnectedComponent.exact (hr _).symm
  let p (v) := Classical.choice (he v)
  refine ⟨fun v => decide (Even (p v).length),?_⟩
  intro a b hab
  have hr' : root b = root a := congrArg r (ConnectedComponent.sound hab.reachable).symm
  have hp := even_walk h a ((cons hab ((p b).copy rfl hr')).append (p a).reverse)
  rw [length_append,length_cons,length_copy,length_reverse,Nat.even_iff] at hp
  rw [Ne,decide_eq_decide,Nat.even_iff,Nat.even_iff]
  omega

end MAP.Weighted
