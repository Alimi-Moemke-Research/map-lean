/- SPDX-License-Identifier: Apache-2.0 -/
module

public import SparseClasses
public import SparseTriples
public import MAP.SparseCutsCore
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-!
# Computing the designated shores

The triple enumeration orients each shore away from the first declared
vertex. Filtering by the small-link mass then gives exactly the oriented
family used in the laminarity theorem.
-/

@[expose] public section
namespace MAP.Backend.Thin

open Finset Cslib.Multigraph Cslib.WeightedCut Turing.MultiTapeTM

variable (I : Input) (p : Face.Point) (q : ℕ) (A : List ℕ)

def designated : List (List ℕ) :=
  (triples I (big I p q ++ A) (mid I p q)).filter (light I p q)

@[fun_prop] theorem designated_polytime :
    ComputableInPolyTime (fun x : ((Input × Face.Point) × ℕ) × List ℕ =>
      designated x.1.1.1 x.1.1.2 x.1.2 x.2)
      (encProd encThreshold encNames) (encList encNames) := by
  have hp := ComputableInPolyTime.fst encThreshold encNames
  have ha := ComputableInPolyTime.snd encThreshold encNames
  have ht := (ComputableInPolyTime.listAppend encNat).comp ((big_polytime.comp hp).prod ha)
  have he := triples_polytime.comp ((hp.fst'.fst'.prod ht).prod (mid_polytime.comp hp))
  exact ComputableInPolyTime.filterWith light_polytime hp he

variable (h : Valid I) (hi : (network I h).IsInstance)
    (hp : p.1.length = I.2.2.length) (hd : 0 < p.2)
    (hx : (network I h).LPFeasible (Face.decode I h p)) (hq : 4 ≤ q)

include hi in
theorem vertices_ne_nil : I.1 ≠ [] := by
  obtain ⟨v⟩ : Nonempty (Vtx I) := Fintype.card_pos_iff.mp (by have := hi.1; omega)
  exact List.ne_nil_of_mem v.property

local notation "G" => network I h
local notation "x" => Face.decode I h p
local notation "t" => (1 / (q : ℝ))

include hi hp hd hx hq in
theorem designated_spec (h3 : Sparse.AtThree G x t (selection I.2.2 A)) :
    shores I (designated I p q A) =
      Sparse.shores G x t (selection I.2.2 A) (root I (vertices_ne_nil I h hi)) := by
  have hb := big_spec I p q h hp hd hx hq
  have hm := mid_spec I p q h hp hd hx hq
  have hl := light_spec I p q h hp hd hx hq
  have he (S : Finset (Vtx I)) :
      (∃ row ∈ triples I (big I p q ++ A) (mid I p q), shore I row = S) ↔
      IsNonTrivialCut S ∧ Sparse.fixed G x t (selection I.2.2 A) S = 0 ∧
        (Sparse.boundary G x t S).card = 3 ∧ root I (vertices_ne_nil I h hi) ∉ S := by
    have ht := triples_spec I (big I p q ++ A) (mid I p q) h (vertices_ne_nil I h hi)
      (by rw [selection_append,hb,hm]; exact h3) S
    rw [selection_append,hb,hm] at ht
    refine ht.trans (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_)))
    constructor
    · exact fun H hr => H _ hr rfl
    · intro hr v hv hv'
      exact hr ((show v = root I (vertices_ne_nil I h hi) from Subtype.ext hv') ▸ hv)
  ext S
  rw [mem_shores,Sparse.mem_shores]
  constructor
  · rintro ⟨row,hrow,rfl⟩
    obtain ⟨hr,hsmall⟩ := List.mem_filter.mp hrow
    obtain ⟨hs,hz,hb',hr'⟩ := (he _).mp ⟨row,hr,rfl⟩
    exact ⟨⟨hs,hz,hb',(hl row).mp hsmall⟩,hr'⟩
  · rintro ⟨⟨hs,hz,hb',hsmall⟩,hr'⟩
    obtain ⟨row,hr,rfl⟩ := (he S).mpr ⟨hs,hz,hb',hr'⟩
    exact ⟨row,List.mem_filter.mpr ⟨hr,(hl row).mpr hsmall⟩,rfl⟩

end MAP.Backend.Thin
