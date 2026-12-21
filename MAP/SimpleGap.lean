/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.CliqueLift
public import MAP.UniformGap

/-!
# Restriction to simple graphs

The clique expansion keeps the same paid coordinates and preserves both
feasible regions. Thus for each fixed demand the set of valid factors is
unchanged when we require the entire network to be simple.
-/

@[expose] public section
namespace MAP.UniformGap

theorem same_factors (q : ℕ) : factors q true = factors q false := by
  classical
  apply Set.ext
  intro c
  constructor
  · intro hc V F E _ _ _ _ _ _ G hn _ x hx hh hopt
    have hu := CliqueLift.uniformLP_iff G q
    obtain ⟨Q,hq,hb⟩ := hc _ _ _ (CliqueLift.network G q)
      (CliqueLift.card_vertex G q hn) (fun _ => CliqueLift.simple G q)
      x ((hu x).mpr hx) hh (fun y hy => hopt y ((hu y).mp hy))
    exact ⟨Q,(CliqueLift.uniformFeasible_iff G q Q).mp hq,hb⟩
  · intro hc V F E _ _ _ _ _ _ G hn _ x hx hh hopt
    exact hc V F E G hn (by simp) x hx hh hopt

/-- On simple graphs as well, the exact gap is 4/3 for positive even
demand and 2 for odd demand. -/
theorem sharp_simple_gap {q : ℕ} (hq : 0 < q) :
    IsLeast (factors q true) (factor q) := by
  rw [same_factors]
  exact sharp_gap hq

end MAP.UniformGap
