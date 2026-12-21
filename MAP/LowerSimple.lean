/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.LowerGraph
import Mathlib.Algebra.BigOperators.Fin

/-!
# Size, perfect free matching and simplicity of the lower-bound family

A vertex determines its incident free label directly. We check that
the two endpoints of every free edge give back its label. This proves
disjointness, and a count shows that all vertices are covered.
-/

@[expose] public section
namespace MAP.Lower

open Finset Cslib.Multigraph

variable {k : ℕ}

theorem card_triangle (hk : 2 ≤ k) : Fintype.card (Triangle k) = 3*k-2 := by
  simp only [Triangle,Fintype.card_sum,Fintype.card_fin]
  omega

theorem card_vertex (hk : 2 ≤ k) : Fintype.card (Vertex k) = 10*k-4 := by
  simp only [Vertex,Fintype.card_sum,Fintype.card_prod,card_triangle hk,Fintype.card_fin]
  omega

theorem card_free (hk : 2 ≤ k) : Fintype.card (Free k) = 5*k-2 := by
  simp only [Free,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  omega

theorem card_original (k : ℕ) : Fintype.card (Original k) = 2*k+1 := by
  simp only [Original,Fintype.card_sum,Fintype.card_fin]
  omega

theorem card_paid (hk : 2 ≤ k) : Fintype.card (Paid k) = 11*k-5 := by
  simp only [Paid,Fintype.card_sum,Fintype.card_prod,card_triangle hk,Fintype.card_fin]
  omega

theorem twice_card_free (k : ℕ) : 2 * Fintype.card (Free k) = Fintype.card (Vertex k) := by
  simp only [Free,Vertex,Triangle,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_fin]
  omega

/-- Decompose a sum on paid labels into the two original families
and a sum of the three internal costs for each triangle. -/
theorem sum_paid {R : Type*} [AddCommMonoid R] (x : Paid k → R) :
    ∑ e, x e = (∑ i, x (f i)) + (∑ i, x (g i)) +
      ∑ T, (x (tri T 0) + x (tri T 1) + x (tri T 2)) := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three]

/-- Split a sum by the four types of free edges. -/
theorem sum_free {R : Type*} [AddCommMonoid R] (x : Free k → R) :
    ∑ e, x e = (∑ i, x (path i)) + ((∑ i, x (pendant i)) +
      ((∑ j, x (stem j)) + ∑ j, ∑ b, x (bridge j b))) := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type]

theorem sum_triangle {R : Type*} [AddCommMonoid R] (x : Triangle k → R) :
    ∑ T, x T = (∑ i, x (spine i)) + ((∑ j, x (armA j)) + ∑ j, x (armB j)) := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]

/-- The free label incident to a vertex. -/
def owner : Vertex k → Free k
  | .inl i =>
    if h : i.val = 0 then path 0
    else if h' : i.val ≤ k then pendant ⟨i.val-1,by omega⟩
    else path (Fin.last k)
  | .inr (.inl i,c) =>
    if c = 0 then
      if h : i.val = 0 then pendant i else stem ⟨i.val-1,by omega⟩
    else if c = 1 then path i.castSucc else path i.succ
  | .inr (.inr (.inl j),c) =>
    if c = 0 then pendant ⟨j.val+1,by omega⟩ else bridge j (decide (c = 2))
  | .inr (.inr (.inr j),c) =>
    if c = 0 then stem j else bridge j (decide (c = 2))

@[simp] theorem owner_pathLeft (i : Fin (k+1)) : owner (pathLeft i) = path i := by
  unfold pathLeft
  split
  next h => simp [owner,path,Fin.ext_iff,h]
  next h =>
    simp [owner,path,Fin.ext_iff]
    omega

@[simp] theorem owner_pathRight (i : Fin (k+1)) : owner (pathRight i) = path i := by
  unfold pathRight
  split
  · simp [owner,path]
  · simp [owner,path,Fin.ext_iff]
    omega

@[simp] theorem owner_pendantEnd (i : Fin k) : owner (pendantEnd i) = pendant i := by
  unfold pendantEnd
  split
  next h => simp [owner,h]
  next h =>
    simp [owner,pendant,Fin.ext_iff]
    omega

theorem owner_of_mem {v : Vertex k} {e : Free k} (h : v ∈ free e) : owner v = e := by
  rcases e with i | i | j | ⟨j,b⟩
  · rw [free,Sym2.mem_iff] at h
    rcases h with rfl | rfl
    · exact owner_pathLeft i
    exact owner_pathRight i
  · rw [free,Sym2.mem_iff] at h
    rcases h with rfl | rfl
    · simp [owner,pendant,i.isLt]
    exact owner_pendantEnd i
  · rw [free,Sym2.mem_iff] at h
    rcases h with rfl | rfl <;> simp [owner,stem]
  · rw [free,Sym2.mem_iff] at h
    rcases h with rfl | rfl <;> cases b <;> rfl

theorem free_injective (k : ℕ) : Function.Injective (free (k := k)) := by
  intro e d hed
  obtain ⟨v,hv⟩ : ∃ v, v ∈ free e := by
    obtain ⟨a,b⟩ := free e
    exact ⟨a,Sym2.mem_mk_left ..⟩
  exact (owner_of_mem hv).symm.trans (owner_of_mem (hed ▸ hv))

theorem free_matching (k : ℕ) : (network k).FreeMatching := by
  intro v
  refine card_le_one.mpr ?_
  intro a ha b hb
  exact (owner_of_mem (mem_incidence.mp ha).1).symm.trans
    (owner_of_mem (mem_incidence.mp hb).1)

theorem covered (k : ℕ) :
    (univ : Finset (Free k)).biUnion (fun e => (free e).toFinset) = univ := by
  have hd : (Set.univ : Set (Free k)).PairwiseDisjoint (fun e => (free e).toFinset) := by
    intro e _ d _ hne
    refine disjoint_left.mpr fun v he hd => hne ?_
    exact (owner_of_mem (Sym2.mem_toFinset.mp he)).symm.trans
      (owner_of_mem (Sym2.mem_toFinset.mp hd))
  refine eq_of_subset_of_card_le (subset_univ _) ?_
  rw [card_biUnion (by simpa only [coe_univ] using hd)]
  simp only [Sym2.card_toFinset_of_not_isDiag _ (free_loopless _),sum_const,card_univ,
    smul_eq_mul,← twice_card_free k]
  exact le_of_eq (Nat.mul_comm ..)

@[simp] theorem mem_free_iff {e : Free k} {v : Vertex k} : v ∈ free e ↔ owner v = e := by
  refine ⟨owner_of_mem,?_⟩
  rintro rfl
  have h := mem_univ v
  rw [← covered k] at h
  obtain ⟨d,_,hd⟩ := mem_biUnion.mp h
  have hm := Sym2.mem_toFinset.mp hd
  rwa [owner_of_mem hm]

theorem incidence_eq (v : Vertex k) : incidence free v = {owner v} := by
  ext e
  rw [mem_incidence,mem_free_iff,mem_singleton,and_iff_left (free_loopless e),eq_comm]

/-- Every vertex belongs to exactly one free edge. -/
theorem perfect (v : Vertex k) : (incidence (network k).free v).card = 1 := by
  rw [network_free,incidence_eq,card_singleton]

theorem singleton_free_owner (v : Vertex k) : edgeCut free {v} = {owner v} := by
  ext e
  rw [mem_singleton,← eq_comm,← mem_free_iff,mem_edgeCut]
  constructor
  · rintro ⟨x,hx,y,_,he⟩
    obtain rfl := mem_singleton.mp hx
    rw [he]
    exact Sym2.mem_mk_left ..
  intro h
  obtain ⟨w,hw⟩ := Sym2.mem_iff_exists.mp h
  have hn := free_loopless e
  rw [hw,Sym2.mk_isDiag_iff] at hn
  exact ⟨v,mem_singleton_self _,w,mem_compl.mpr (fun h => hn (mem_singleton.mp h).symm),hw⟩

/-- Distinct labels of the three internal edges describe distinct
unordered pairs of corners. -/
private theorem opposite_injective : ∀ i j : Fin 3,
    (i+1 = j+1 ∧ i+2 = j+2 ∨ i+1 = j+2 ∧ i+2 = j+1) → i = j := by decide

private theorem f_ne_g (i : Fin (k+1)) (j : Fin k) : paid (f i) ≠ paid (g j) := by
  rw [paid,paid,gEnd,ne_eq,Sym2.eq_iff]
  split <;> simp [leaf,corner,Fin.ext_iff]
  omega

theorem paid_injective (k : ℕ) : Function.Injective (paid (k := k)) := by
  intro a b he
  rcases a with (i | i) | ⟨T,i⟩ <;> rcases b with (j | j) | ⟨R,j⟩
  · rw [paid,paid,Sym2.eq_iff] at he
    have hij : i = j := by
      simp only [leaf,Sum.inl.injEq,Fin.ext_iff,Fin.val_castSucc,Fin.val_succ] at he
      omega
    rw [hij]
  · exact False.elim (f_ne_g i j he)
  · simp [paid,leaf,corner] at he
  · exact False.elim (f_ne_g j i he.symm)
  · rw [paid,paid,Sym2.eq_iff,gEnd,gEnd] at he
    have hij : i = j := by
      split at he <;> split at he <;> simp [leaf,corner,Fin.ext_iff] at he <;> omega
    rw [hij]
  · simp [paid,leaf,corner] at he
  · simp [paid,leaf,corner] at he
  · simp [paid,leaf,corner] at he
  · simp only [paid,Sym2.eq_iff,corner,Sum.inr.injEq,Prod.mk.injEq] at he
    have hTR : T = R := he.elim (fun h => h.1.1) (fun h => h.1.1)
    have hij := opposite_injective i j
      (he.imp (fun h => ⟨h.1.2,h.2.2⟩) (fun h => ⟨h.1.2,h.2.2⟩))
    rw [hTR,hij]

/-- Distinct leaves have distinct free labels. -/
theorem owner_leaf_injective (hk : 2 ≤ k) :
    Function.Injective (fun i : Fin (k+2) => owner (leaf i)) := by
  intro i j he
  simp only [owner] at he
  split_ifs at he <;> simp only [path,pendant,Sum.inl.injEq,Sum.inr.injEq,
    Fin.ext_iff,Fin.val_zero,Fin.val_last] at he <;> omega

/-- None of the three internal triangle edges is free. -/
theorem free_ne_corner (e : Free k) (T : Triangle k) (a b : Fin 3) :
    free e ≠ s(corner T a,corner T b) := by
  intro he
  rcases e with i | i | j | ⟨j,d⟩
  · rw [free,pathLeft,pathRight,Sym2.eq_iff] at he
    split at he <;> split at he <;> simp only [leaf,corner,spine,Sum.inl_ne_inr,
      Sum.inr.injEq,Prod.mk.injEq] at he <;> grind
  · simp [free,leaf,corner] at he
  · rw [free,Sym2.eq_iff] at he
    simp only [corner,spine,armB,Sum.inr.injEq,Prod.mk.injEq] at he
    grind
  · rw [free,Sym2.eq_iff] at he
    simp only [corner,armA,armB,Sum.inr.injEq,Prod.mk.injEq] at he
    grind

private theorem owner_eq_of_free {e : Free k} {a b : Vertex k} (h : free e = s(a,b)) :
    owner a = owner b :=
  (owner_of_mem (e := e) (by rw [h]; exact Sym2.mem_mk_left ..)).trans
    (owner_of_mem (e := e) (by rw [h]; exact Sym2.mem_mk_right ..)).symm

theorem free_ne_paid (hk : 2 ≤ k) (e : Free k) (d : Paid k) : free e ≠ paid d := by
  intro he
  rcases d with (i | i) | ⟨T,c⟩
  · rw [paid] at he
    have := owner_leaf_injective hk (owner_eq_of_free he)
    simp only [Fin.ext_iff,Fin.val_castSucc,Fin.val_succ] at this
    omega
  · rw [paid,gEnd] at he
    split at he
    · have h := owner_eq_of_free he
      simp only [owner,ite_true,Fin.val_castSucc] at h
      split_ifs at h
      simp only [pendant,Sum.inr.injEq,Sum.inl.injEq,Fin.ext_iff] at h
      omega
    · have := owner_leaf_injective hk (owner_eq_of_free he)
      simp only [Fin.ext_iff,Fin.val_castSucc,Fin.val_last] at this
      omega
  · exact free_ne_corner e T _ _ he

/-- The combined free and paid edge set has no repeated unordered pair. -/
theorem simple (hk : 2 ≤ k) :
    Function.Injective (Sum.elim (network k).free (network k).paid) := by
  rintro (e|e) (d|d) h
  · exact congrArg Sum.inl (free_injective k h)
  · exact False.elim (free_ne_paid hk e d h)
  · exact False.elim (free_ne_paid hk d e h.symm)
  exact congrArg Sum.inr (paid_injective k h)

end MAP.Lower
