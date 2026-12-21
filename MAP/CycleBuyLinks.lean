/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.CycleBuyPoints

/-!
# Distinct original labels for the second matching

If a matching edge lies inside one block, the cycle consists of just
that block. The prescribed paid edge then realizes the common pair.
A duplicate label on two different matching edges would force their
four points to fill two flexible blocks, contradicting the presence
of a genuine pair on the connected cycle.
-/

@[expose] public section
namespace MAP.Endpoint.Cycle

open Finset Cslib.Combinatorics.HamiltonianAndGallai

variable {V F E : Type} {G : Network V F E} {A : Finset G.Block}
    [DecidableEq V] [DecidableEq F] [Fintype F] {hm : G.FreeMatching} {o : Orientation G}

/-- A realization also permits a paid edge parallel to its free pair. -/
def Realizes (G : Network V F E) (A : Finset G.Block) (hm : G.FreeMatching)
    (o : Orientation G) (a : Sym2 (Point G A)) (e : E) : Prop :=
  ∃ p q x y, a = s(p,q) ∧ G.paid e = s(x,y) ∧
    Admits G A hm o ∅ x p ∧ Admits G A hm o ∅ y q

variable [Fintype V]

/-- Connectivity under the two matchings, in the form supplied by
the matching exchange in the separator. -/
abbrev Joined (T : Finset (Point G A)) (N : Finset (Sym2 (Point G A))) : Prop :=
  ∀ R : Point G A → Prop,
    (∀ a ∈ T, ∀ c, s(a,c) ∈ matching G A ∨ s(a,c) ∈ N → (R a ↔ R c)) →
    ∀ a ∈ T, ∀ c ∈ T, R a ↔ R c

variable {T : Finset (Point G A)} {N : Finset (Sym2 (Point G A))}
    {a a' : Sym2 (Point G A)} {p q p' q' b w v : Point G A}
    {x y : V} {e : E} {j : F}

private theorem tag_propagate (hc : Joined T N) (R : Option G.Block → Prop)
    (step : ∀ u z, s(u,z) ∈ N → R (tag G A u) → R (tag G A z))
    (hp : p ∈ T) (hq : q ∈ T) : R (tag G A p) ↔ R (tag G A q) := by
  apply hc (fun u => R (tag G A u)) _ _ hp _ hq
  intro u _ z h
  rcases h with h | h
  · rw [matching_tag G A h]
  · exact ⟨step u z h,step z u (by rwa [Sym2.eq_swap])⟩

variable [Fintype E] (hn : IsEdgeMatching (graph G A hm o ∅) N)
    (hcov : matchedFinset N = T) (hc : Joined T N)

include hn hcov hc in
private theorem common_pair (hpq : s(p,q) ∈ N) (ht : tag G A p = tag G A q)
    (hwv : s(w,v) ∈ N) : s(p,q) = s(w,v) := by
  have hadj : (graph G A hm o ∅).Adj p q := (graph G A hm o ∅).mem_edgeFinset.mp (hn.1 hpq)
  have hqp : s(q,p) ∈ N := by rwa [Sym2.eq_swap]
  have step (u z : Point G A) (h : s(u,z) ∈ N) (hu : tag G A u = tag G A p) :
      tag G A z = tag G A p := by
    rcases tag_pair hadj.ne ht hu with rfl | rfl
    · rwa [edgeMatching_eq_of_mk_mem hn h hpq,eq_comm]
    · rw [edgeMatching_eq_of_mk_mem hn h hqp]
  have hp := in_cycle hcov hpq (Sym2.mem_mk_left ..)
  have hw := in_cycle hcov hwv (Sym2.mem_mk_left ..)
  have he := (tag_propagate hc (fun z => z = tag G A p) step hp hw).mp rfl
  rcases tag_pair hadj.ne ht he with h | h
  · subst w
    rw [edgeMatching_eq_of_mk_mem hn hpq hwv]
  · subst w
    rw [edgeMatching_eq_of_mk_mem hn hwv hqp,Sym2.eq_swap]

include hn hcov hc in
theorem realizes_exists (hwv : s(w,v) ∈ N) (he : G.paid e = s(x,y))
    (hx : project G A hm o x = w) (hy : project G A hm o y = v)
    (ha : a ∈ N) : ∃ d, Realizes G A hm o a d := by
  obtain ⟨p,q⟩ := a
  have hadj : (graph G A hm o ∅).Adj p q := (graph G A hm o ∅).mem_edgeFinset.mp (hn.1 ha)
  rcases hadj.2 with ht | ⟨d,_,r,s,hd,hr,hs⟩
  · subst w v
    exact ⟨e,_,_,x,y,common_pair hn hcov hc ha ht hwv,he,⟨rfl,.inl rfl⟩,⟨rfl,.inl rfl⟩⟩
  · exact ⟨d,p,q,r,s,rfl,hd,hr,hs⟩

include hn hcov hc in
private theorem same_label (hb : b ∈ T) (hj : tag G A b = some (.inl j))
    (h : s(p,q) ∈ N) (h' : s(p',q') ∈ N)
    (hx : Admits G A hm o ∅ x p) (hy : Admits G A hm o ∅ y q)
    (hx' : Admits G A hm o ∅ x p') (hy' : Admits G A hm o ∅ y q') :
    s(p,q) = s(p',q') := by
  by_contra hne
  have hg : s(q,p) ∈ N := by rwa [Sym2.eq_swap]
  have hg' : s(q',p') ∈ N := by rwa [Sym2.eq_swap]
  have hp : p ≠ p' := by
    rintro rfl
    exact hne (by rw [edgeMatching_eq_of_mk_mem hn h h'])
  have hq : q ≠ q' := by
    rintro rfl
    exact hne (by rw [edgeMatching_eq_of_mk_mem hn hg hg'])
  have hpt := hx.1.trans hx'.1.symm
  have hqt := hy.1.trans hy'.1.symm
  let R : Option G.Block → Prop := fun z => z = tag G A p ∨ z = tag G A q
  have step (u z : Point G A) (huz : s(u,z) ∈ N) (hu : R (tag G A u)) :
      R (tag G A z) := by
    rcases hu with hu | hu
    · rcases tag_pair hp hpt hu with hu | hu <;> subst u
      · rw [edgeMatching_eq_of_mk_mem hn huz h]
        exact .inr rfl
      · rw [edgeMatching_eq_of_mk_mem hn huz h']
        exact .inr hqt.symm
    · rcases tag_pair hq hqt hu with hu | hu <;> subst u
      · rw [edgeMatching_eq_of_mk_mem hn huz hg]
        exact .inl rfl
      · rw [edgeMatching_eq_of_mk_mem hn huz hg']
        exact .inl hpt.symm
  rcases (tag_propagate hc R step (in_cycle hcov h (Sym2.mem_mk_left ..)) hb).mp
    (.inl rfl) with he | he
  · have hs := he.symm.trans hj
    exact hp ((rigid_project hx hs).trans (rigid_project hx' (hpt.symm.trans hs)).symm)
  · have hs := he.symm.trans hj
    exact hq ((rigid_project hy hs).trans (rigid_project hy' (hqt.symm.trans hs)).symm)

include hn hcov hc in
theorem realizes_unique (hb : b ∈ T) (hj : tag G A b = some (.inl j))
    (ha : a ∈ N) (ha' : a' ∈ N) (hreal : Realizes G A hm o a e)
    (hreal' : Realizes G A hm o a' e) : a = a' := by
  obtain ⟨p,q,x,y,rfl,he,hx,hy⟩ := hreal
  obtain ⟨p',q',x',y',rfl,he',hx',hy'⟩ := hreal'
  rcases Sym2.eq_iff.mp (he.symm.trans he') with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> subst x' y'
  · exact same_label hn hcov hc hb hj ha ha' hx hy hx' hy'
  · have hg : s(q',p') ∈ N := by rwa [Sym2.eq_swap]
    exact (same_label hn hcov hc hb hj ha hg hx hy hy' hx').trans (by rw [Sym2.eq_swap])

end MAP.Endpoint.Cycle
