/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.JoinDominantCore

/-!
# Complementation of odd cuts
-/

@[expose] public section
namespace MAP.Join

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] (T : Finset V)

theorem odd_compl (hT : T.card % 2 = 0) {S : Finset V}
    (ho : (S ∩ T).card % 2 = 1) : (Sᶜ ∩ T).card % 2 = 1 := by
  have he : (S ∩ T) ∪ (Sᶜ ∩ T) = T := by ext v; simp; grind
  have hd : Disjoint (S ∩ T) (Sᶜ ∩ T) :=
    disjoint_left.mpr fun _ hv hv' => (mem_compl.mp (mem_inter.mp hv').1) (mem_inter.mp hv).1
  have h := card_union_of_disjoint hd
  rw [he] at h
  omega

end MAP.Join
