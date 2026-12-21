/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.RoundRun
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Relabelling the edges of a rounded multigraph

A bijection preserving endpoints and weights preserves each cut capacity.
Pulling the two decision sets back along this bijection transports a
completed rounding, including its bound on the number of decreases.
-/

@[expose] public section
namespace MAP.EvenCuts

open Finset Cslib.Multigraph

variable {V E E' : Type} [Fintype V] [Fintype E] [Fintype E'] [DecidableEq V]
    {G : E → Sym2 V} {H : E' → Sym2 V} {w : E → ℕ} {w' z : E' → ℕ} {k : ℕ}

theorem cap_relabel (a : E ≃ E') (hG : ∀ e, H (a e) = G e) (hw : ∀ e, w' (a e) = w e)
    (S : Finset V) : cap G w S = cap H w' S := by
  unfold cap
  exact sum_equiv a (fun e => by rw [mem_edgeCut,mem_edgeCut,hG]) (fun e _ => (hw e).symm)

theorem safe_relabel (a : E ≃ E') (hG : ∀ e, H (a e) = G e) (hw : ∀ e, w' (a e) = w e) :
    Safe G w k ↔ Safe H w' k := by
  simp only [Safe,cap_relabel a hG hw]

theorem candidates_relabel (a : E ≃ E') (hw : ∀ e, w' (a e) = w e) :
    candidates w = (candidates w').map a.symm.toEmbedding := by
  ext e
  rw [mem_map_equiv,Equiv.symm_symm,mem_candidates,mem_candidates,hw]

variable [DecidableEq E] [DecidableEq E']

theorem Finished.relabel (hf : Finished H w' z k) (a : E ≃ E')
    (hG : ∀ e, H (a e) = G e) (hw : ∀ e, w' (a e) = w e) :
    Finished G w (fun e => z (a e)) k := by
  obtain ⟨D,P,hd,hu,hb,hs,hz⟩ := hf
  refine ⟨D.map a.symm.toEmbedding,P.map a.symm.toEmbedding,(disjoint_map _).mpr hd,?_,?_,?_,?_⟩
  · rw [← map_union,hu,candidates_relabel a hw]
  · rwa [candidates_relabel a hw,card_map,card_map]
  · exact (safe_relabel a hG (fun _ => rfl)).mpr hs
  · funext e
    simp only [hz,change,mem_map_equiv,Equiv.symm_symm,hw]

end MAP.EvenCuts
