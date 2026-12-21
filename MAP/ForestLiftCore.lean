/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.ForestCore
public import MAP.Contraction

/-!
# Suppressing free path interiors

A compressed instance has one vertex per terminal, a single free
edge for each pair of distinct terminals in a common component, and
one paid label for each original link between terminals.
-/

@[expose] public section
namespace MAP.Forest

variable {V F E W F' E' : Type} [Fintype V] [Fintype F] [DecidableEq V]

structure Compression (G : Network V F E) (H : Network W F' E')
    (π : W ↪ V) (ι : E' ↪ E) : Prop where
  vertices (v : V) : (∃ w, π w = v) ↔ v ∈ terminals G
  links (e : E') : (H.paid e).map π = G.paid (ι e)
  paid (e : E) (he : ∀ v ∈ G.paid e, v ∈ terminals G) : ∃ f, ι f = e
  free_inj : Function.Injective H.free
  pairs (a b : W) (hne : a ≠ b) :
    (∃ f, H.free f = s(a,b)) ↔ ∃ K ∈ parts G, π a ∈ K ∧ π b ∈ K

end MAP.Forest
