/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Realize
public import MAP.Contraction

/-!
# Connectivity of blocks visited by an ear

Successive inactive blocks on a realized ear are adjacent in the contracted
graph. Thus the new blocks alone induce a connected subgraph, even if the
two contacts lie on the same block.
-/

@[expose] public section
namespace MAP.Endpoint
open SimpleGraph

variable {W : Type*} {K : SimpleGraph W} {U : Set W} {a : W} {l : List W}

private theorem reach_chain (hc : (a :: l).IsChain K.Adj) (hs : ∀ b ∈ a :: l, b ∈ U)
    (b : W) (hb : b ∈ a :: l) :
    (K.induce U).Reachable ⟨a,hs _ List.mem_cons_self⟩ ⟨b,hs _ hb⟩ := by
  induction l generalizing a with
  | nil =>
    obtain rfl := List.mem_singleton.mp hb
    exact .rfl
  | cons c cs ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact .rfl
    obtain ⟨hac,ht⟩ := List.isChain_cons_cons.mp hc
    have hu : ∀ b ∈ c :: cs, b ∈ U := fun b h => hs b (List.mem_cons_of_mem _ h)
    have hadj : (K.induce U).Adj ⟨a,hs _ List.mem_cons_self⟩ ⟨c,hu _ List.mem_cons_self⟩ := hac
    exact hadj.reachable.trans (ih ht hu hb)

private theorem connected_chain [DecidableEq W] (hc : l.IsChain K.Adj) (hne : l ≠ []) :
    (K.induce (l.toFinset : Set W)).Connected := by
  cases l with
  | nil => exact False.elim (hne rfl)
  | cons a l =>
    let U : Set W := (a :: l).toFinset
    have hs : ∀ b ∈ a :: l, b ∈ U := fun _ h => List.mem_toFinset.mpr h
    have hr (b : U) : (K.induce U).Reachable ⟨a,hs _ List.mem_cons_self⟩ b :=
      reach_chain hc hs b.val (List.mem_toFinset.mp b.property)
    exact { nonempty := ⟨⟨a,hs _ List.mem_cons_self⟩⟩
            preconnected := fun x y => (hr x).symm.trans (hr y) }

variable {V F E : Type} {G : Network V F E} {A : Finset G.Block}
    [DecidableEq V] [DecidableEq F] [Fintype F]
    {hm : G.FreeMatching} {o : Orientation G} {S : Finset F}
    {p : Point G A} {L : List (Inactive G A × Bool)} {es : List E}

private theorem block_of_admits {x : V} {b : Inactive G A} {t : Bool}
    (h : Admits G A hm o S x (some (b,t))) : G.blockOf hm x = b.val := by
  have he := h.1
  rw [tag_project] at he
  split at he
  · contradiction
  · exact (Option.some.inj he).symm

/-- Each paid step between two inactive blocks survives contraction. -/
theorem Link.block_adj {b c : Inactive G A} {t u : Bool} {e : E}
    (h : Link G A hm o S (some (b,t)) (some (c,u)) e) :
    (G.blockGraph hm).Adj b.val c.val := by
  obtain ⟨hne,x,y,hxy,hx,hy⟩ := h
  have he : (G.paid e).map (G.blockOf hm) = s(b.val,c.val) := by
    rw [hxy,Sym2.map_mk,block_of_admits hx,block_of_admits hy]
  have hl : ¬ ((G.paid e).map (G.blockOf hm)).IsDiag := by
    rw [he,Sym2.mk_isDiag_iff]
    exact fun h => hne (congrArg some h)
  apply (G.blockGraph hm).mem_edgeSet.mp
  rw [← he]
  exact (G.blockEdge hm ⟨e,hl⟩).property

theorem Realized.visited_chain (h : Realized G A hm o S p L es) :
    (L.map fun x => x.1.val).IsChain (G.blockGraph hm).Adj := by
  induction h with
  | last => simp
  | step _ rest ih =>
    cases rest with
    | last => simp
    | step hl _ => exact List.isChain_cons_cons.mpr ⟨hl.block_adj,ih⟩

theorem Realized.nonempty (h : Realized G A hm o S none L es) : L ≠ [] := by
  cases h with
  | last hl => exact False.elim (hl.1 rfl)
  | step => exact List.cons_ne_nil _ _

/-- The newly visited blocks induce a connected subgraph. -/
theorem Realized.visited_connected (h : Realized G A hm o S none L es) :
    ((G.blockGraph hm).induce ((L.map fun x => x.1.val).toFinset : Set G.Block)).Connected :=
  connected_chain h.visited_chain (by simpa using h.nonempty)

end MAP.Endpoint
