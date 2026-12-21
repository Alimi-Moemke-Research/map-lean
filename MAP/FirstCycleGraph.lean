/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.ToughGraph
public import MAP.Matching

/-!
# The component of a specified link in the union of two matchings

A common edge of the matchings forms an isolated pair. Thus in the
component containing a link between distinct free blocks, every edge
of the second matching has a paid realization.
-/

@[expose] public section
namespace MAP.Network

open Finset MAP.Matching
open Cslib.Combinatorics.HamiltonianAndGallai

variable {V F E : Type} (G : Network V F E) (N : Finset (Sym2 V))

/-- The union of the two matchings, regarded as a simple graph. -/
def cycleGraph : SimpleGraph V where
  Adj u v := u ≠ v ∧ ((∃ f, G.free f = s(u,v)) ∨ s(u,v) ∈ N)
  loopless := ⟨fun _ h => h.1 rfl⟩
  symm := ⟨by
    rintro u v ⟨hne,h⟩
    exact ⟨hne.symm,by rw [Sym2.eq_swap]; exact h⟩⟩

variable [DecidableEq V] [Fintype F]

instance cycleGraphDecidable : DecidableRel (G.cycleGraph N).Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ ((∃ f, G.free f = s(u,v)) ∨ s(u,v) ∈ N)))

variable [Fintype V]

/-- The component to be activated, specified by one end of the chosen link. -/
noncomputable def cyclePart (x : V) : Finset V := by
  classical
  exact univ.filter fun v => (G.cycleGraph N).Reachable x v

@[simp] theorem mem_cyclePart {x v : V} :
    v ∈ G.cyclePart N x ↔ (G.cycleGraph N).Reachable x v := by
  classical
  simp [cyclePart]

variable {G N} {x y u v : V} {e : E} {C : Finset V}

theorem cyclePart_closed (hu : u ∈ G.cyclePart N x) (h : (G.cycleGraph N).Adj u v) :
    v ∈ G.cyclePart N x :=
  (G.mem_cyclePart N).mpr (((G.mem_cyclePart N).mp hu).trans h.reachable)

theorem cyclePart_constant (T : V → Prop)
    (hs : ∀ a ∈ G.cyclePart N x, ∀ b, (G.cycleGraph N).Adj a b → (T a ↔ T b))
    (hu : u ∈ G.cyclePart N x) (hv : v ∈ G.cyclePart N x) : T u ↔ T v := by
  have hw {a b : V} (w : (G.cycleGraph N).Walk a b) :
      a ∈ G.cyclePart N x → (T a ↔ T b) := by
    induction w with
    | nil => exact fun _ => Iff.rfl
    | cons h _ ih => exact fun ha => (hs _ ha _ h).trans (ih (cyclePart_closed ha h))
  obtain ⟨w⟩ := ((G.mem_cyclePart N).mp hu).symm.trans ((G.mem_cyclePart N).mp hv)
  exact hw w hu

omit [Fintype V] [Fintype F] [DecidableEq V] in
theorem cycle_free_adj {f : F} (h : G.free f = s(u,v)) :
    (G.cycleGraph N).Adj u v :=
  ⟨by simpa [h,Sym2.mk_isDiag_iff] using G.free_loopless f,.inl ⟨f,h⟩⟩

theorem cycle_free_closed {f : F} (hu : u ∈ G.cyclePart N x)
    (hu' : u ∈ G.free f) (hv' : v ∈ G.free f) : v ∈ G.cyclePart N x := by
  by_cases he : u = v
  · exact he ▸ hu
  exact cyclePart_closed hu (cycle_free_adj
    (Sym2.eq_of_ne_mem he hu' hv' (Sym2.mem_mk_left ..) (Sym2.mem_mk_right ..)))

variable {a b : Sym2 V}

theorem cycle_matched_closed (hu : u ∈ G.cyclePart N x)
    (ha : a ∈ N) (hu' : u ∈ a) (hv' : v ∈ a) : v ∈ G.cyclePart N x := by
  by_cases he : u = v
  · exact he ▸ hu
  have heq : a = s(u,v) :=
    Sym2.eq_of_ne_mem he hu' hv' (Sym2.mem_mk_left ..) (Sym2.mem_mk_right ..)
  exact cyclePart_closed hu ⟨he,.inr (heq ▸ ha)⟩

variable [Fintype E] (hm : G.FreeMatching) (hn : IsEdgeMatching G.fullGraph N)

include hn in
theorem cycle_matched_unique (ha : a ∈ N) (hb : b ∈ N)
    (hua : u ∈ a) (hub : u ∈ b) : a = b :=
  Classical.byContradiction fun he => hn.2 a ha b hb he u ⟨hua,hub⟩

include hm hn in
private theorem common_pair (f : F) (hf : G.free f ∈ N)
    (h : (G.cycleGraph N).Adj u v) (hu : u ∈ G.free f) : v ∈ G.free f := by
  rcases h.2 with ⟨g,hg⟩ | he
  · have hfg := G.free_unique hm hu (show u ∈ G.free g by rw [hg]; simp)
    rw [hfg,hg]
    exact Sym2.mem_mk_right ..
  · rw [cycle_matched_unique hn hf he hu (Sym2.mem_mk_left ..)]
    exact Sym2.mem_mk_right ..

include hn in
/-- Each matching edge meeting the selected component is paid. -/
theorem cycle_paid_exists (he : G.paid e = s(x,y)) (hne : G.blockOf hm x ≠ G.blockOf hm y)
    (hedge : G.paid e ∈ N) (ha : a ∈ lost N (G.cyclePart N x)) :
    ∃ d, G.paid d = a := by
  obtain ⟨ha,u,hu,hua⟩ := mem_filter.mp ha
  obtain ⟨v,rfl⟩ := Sym2.mem_iff_exists.mp hua
  have hadj : G.fullGraph.Adj u v := G.fullGraph.mem_edgeFinset.mp (hn.1 ha)
  rcases G.fullGraph_adj_iff.mp hadj with ⟨f,hf⟩ | hp
  · have hfn : G.free f ∈ N := hf.symm ▸ ha
    have hc : x ∈ G.free f := by
      have hh := cyclePart_constant (G := G) (N := N) (x := x) (fun v => v ∈ G.free f)
        (fun _ _ _ h => ⟨common_pair hm hn f hfn h,common_pair hm hn f hfn h.symm⟩)
        hu (show x ∈ G.cyclePart N x from (G.mem_cyclePart N).mpr .rfl)
      exact hh.mp (by rw [hf]; simp)
    have hfe := cycle_matched_unique hn hfn hedge hc
      (show x ∈ G.paid e by rw [he]; simp)
    exact (hne ((G.same_block_iff hm (fun h => hne (congrArg _ h))).mpr
      ⟨f,hfe.trans he⟩)).elim
  · exact hp

end MAP.Network
