/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.JoinDominantLocal
import MAP.WeightedCoupling
import MAP.EvenCuts
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Gluing distributions along a tight odd cut

Each outcome of either contraction selects exactly one boundary label,
since the expected number is one and every outcome selects at least one.
Couple the children by this label. A missed odd cut would force the same
boundary label to have both ends on each side of the missed cut.
-/

@[expose] public section
noncomputable section
namespace MAP.Join

open Finset Cslib.Multigraph MAP.EvenCuts

variable {V E I J : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : E → Sym2 V} {T S U : Finset V} {x : E → ℝ} {e : E}
    {s : Finset I} {μ : I → ℝ} {L : I → Finset E}

theorem LocalLaw.boundary (hl : LocalLaw G T x S s μ L)
    (ho : (S ∩ T).card % 2 = 1) (ht : ∑ e ∈ edgeCut G S, x e = 1) {i : I} (hi : i ∈ s) :
    (edgeCut G S ∩ L i).card = 1 := by
  let n (j : I) := (edgeCut G S ∩ L j).card
  have hn (j : I) (hj : j ∈ s) : 1 ≤ n j :=
    card_pos.mpr (hl.feasible j hj S Subset.rfl ho)
  have he : (∑ j ∈ s, (n j : ℝ) * μ j) = 1 := by
    calc
      _ = ∑ j ∈ s, ∑ e ∈ edgeCut G S, if e ∈ L j then μ j else 0 := by
        apply sum_congr rfl
        intro j _
        rw [sum_ite_mem,sum_const,nsmul_eq_mul]
      _ = _ := by rw [sum_comm]; simp_rw [hl.marginal]; exact ht
  change n i = 1
  by_contra hne
  have hlt : (∑ j ∈ s, μ j) < ∑ j ∈ s, (n j : ℝ) * μ j := by
    apply sum_lt_sum
    · intro j hj
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (show (1 : ℝ) ≤ n j by exact_mod_cast hn j hj) (hl.pos j hj).le
    · have hlt : 1 < n i := by have := hn i hi; omega
      refine ⟨i,hi,?_⟩
      simpa only [one_mul] using mul_lt_mul_of_pos_right
        (show (1 : ℝ) < n i by exact_mod_cast hlt) (hl.pos i hi)
  rw [hl.total,he] at hlt
  exact lt_irrefl _ hlt

private theorem LocalLaw.test (hl : LocalLaw G T x S s μ L)
    (ho : (S ∩ T).card % 2 = 1) (ht : ∑ e ∈ edgeCut G S, x e = 1) (f : Finset E → ℝ) :
    (∑ i ∈ s, μ i * f (edgeCut G S ∩ L i)) = ∑ e ∈ edgeCut G S, x e * f {e} := by
  calc
    _ = ∑ i ∈ s, ∑ e ∈ edgeCut G S, (if e ∈ L i then μ i else 0) * f {e} := by
      apply sum_congr rfl
      intro i hi
      obtain ⟨e,he⟩ := card_eq_one.mp (hl.boundary ho ht hi)
      simp only [ite_mul,zero_mul,sum_ite_mem,he,sum_singleton]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro e _
      rw [← sum_mul,hl.marginal]

private def first (G : E → Sym2 V) (e : E) := (Quot.out (G e)).1
private def second (G : E → Sym2 V) (e : E) := (Quot.out (G e)).2

omit [DecidableEq E] in
private theorem crosses :
    e ∈ edgeCut G S ↔
      (first G e ∈ S ∧ second G e ∉ S) ∨ (second G e ∈ S ∧ first G e ∉ S) :=
  mem_cut_of_eq (show G e = s(first G e,second G e) from (Quot.out_eq _).symm)

variable {P Q : Finset E}

private def combine (G : E → Sym2 V) (S : Finset V) (P Q : Finset E) :=
  univ.filter (fun e => if first G e ∈ S then e ∈ P else e ∈ Q)

omit [Fintype V] in
private theorem mem_combine :
    e ∈ combine G S P Q ↔ (if first G e ∈ S then e ∈ P else e ∈ Q) := by
  simp [combine]

private theorem left_hits (hp : LocalHit G T S P)
    (heq : edgeCut G S ∩ P = edgeCut G S ∩ Q) :
    LocalHit G T S (combine G S P Q) := by
  intro U hu ho
  obtain ⟨e,he⟩ := hp U hu ho
  obtain ⟨hc,hm⟩ := mem_inter.mp he
  refine ⟨e,mem_inter.mpr ⟨hc,mem_combine.mpr ?_⟩⟩
  split
  · exact hm
  next hn =>
    have hcut : e ∈ edgeCut G S := by
      rcases crosses.mp hc with h | h
      · exact (hn (hu h.1)).elim
      · exact crosses.mpr (.inr ⟨hu h.1,hn⟩)
    exact (mem_inter.mp (heq ▸ (mem_inter.mpr ⟨hcut,hm⟩ : e ∈ edgeCut G S ∩ P))).2

private theorem right_hits (hq : LocalHit G T Sᶜ Q)
    (heq : edgeCut G S ∩ P = edgeCut G S ∩ Q) :
    LocalHit G T Sᶜ (combine G S P Q) := by
  intro U hu ho
  obtain ⟨e,he⟩ := hq U hu ho
  obtain ⟨hc,hm⟩ := mem_inter.mp he
  refine ⟨e,mem_inter.mpr ⟨hc,mem_combine.mpr ?_⟩⟩
  split
  next hy =>
    have hcut : e ∈ edgeCut G S := by
      rcases crosses.mp hc with h | h
      · exact (mem_compl.mp (hu h.1) hy).elim
      · exact crosses.mpr (.inl ⟨hy,mem_compl.mp (hu h.1)⟩)
    exact (mem_inter.mp (heq.symm ▸ (mem_inter.mpr ⟨hcut,hm⟩ : e ∈ edgeCut G S ∩ Q))).2
  · exact hm

private theorem force_side (hp : LocalHit G T S P)
    (ho : ((U ∩ S) ∩ T).card % 2 = 1) (hm : ¬ (edgeCut G U ∩ P).Nonempty) :
    ∃ e ∈ edgeCut G S ∩ P, first G e ∈ U := by
  obtain ⟨e,he⟩ := hp (U ∩ S) inter_subset_right ho
  obtain ⟨hc,he'⟩ := mem_inter.mp he
  have hn : e ∉ edgeCut G U := fun h => hm ⟨e,mem_inter.mpr ⟨h,he'⟩⟩
  rw [crosses] at hn
  rw [crosses] at hc
  simp only [mem_inter] at hc
  refine ⟨e,mem_inter.mpr ⟨crosses.mpr ?_,he'⟩,?_⟩ <;> grind

private theorem force_boundary (hp : LocalHit G T S P) (hq : LocalHit G T Sᶜ P)
    (ho : (U ∩ T).card % 2 = 1) (hm : ¬ (edgeCut G U ∩ P).Nonempty) :
    ∃ e ∈ edgeCut G S ∩ P, first G e ∈ U := by
  by_cases h : ((U ∩ S) ∩ T).card % 2 = 1
  · exact force_side hp h hm
  have hd : Disjoint ((U ∩ S) ∩ T) ((U ∩ Sᶜ) ∩ T) :=
    disjoint_left.mpr fun _ hv hv' =>
      mem_compl.mp (mem_inter.mp (mem_inter.mp hv').1).2 (mem_inter.mp (mem_inter.mp hv).1).2
  have hu : (U ∩ S) ∩ T ∪ (U ∩ Sᶜ) ∩ T = U ∩ T := by
    ext v
    simp
    grind
  have hcard := card_union_of_disjoint hd
  rw [hu] at hcard
  have h' := force_side hq (U := U) (by omega) hm
  rwa [edgeCut_compl] at h'

private theorem combine_hits (hT : T.card % 2 = 0)
    (hp : LocalHit G T S P) (hq : LocalHit G T Sᶜ Q)
    (hcard : (edgeCut G S ∩ P).card = 1) (heq : edgeCut G S ∩ P = edgeCut G S ∩ Q) :
    Hit G T (combine G S P Q) := by
  intro U ho
  by_contra hm
  have hp' := left_hits hp heq
  have hq' := right_hits hq heq
  obtain ⟨e,he,hmem⟩ := force_boundary hp' hq' ho hm
  obtain ⟨f,hf,hn⟩ := force_boundary hp' hq' (odd_compl T hT ho)
    (by rwa [edgeCut_compl])
  have hsub : edgeCut G S ∩ combine G S P Q ⊆ edgeCut G S ∩ P := by
    intro g hg
    obtain ⟨hc,hg'⟩ := mem_inter.mp hg
    have hg'' := mem_combine.mp hg'
    split at hg''
    · exact mem_inter.mpr ⟨hc,hg''⟩
    · rw [heq]
      exact mem_inter.mpr ⟨hc,hg''⟩
  obtain rfl := card_le_one.mp hcard.le e (hsub he) f (hsub hf)
  exact mem_compl.mp hn hmem

/-- Coupling by the common boundary label preserves every original
marginal, including those of labels that became loops on one side. -/
theorem Split.glue (h : Split G T x S) (hT : T.card % 2 = 0)
    (hl : HasLocalLaw G T x S) (hr : HasLocalLaw G T x Sᶜ) : HasLaw G T x := by
  obtain ⟨I,s,μ,L,hl⟩ := hl
  obtain ⟨J,t,ν,R,hr⟩ := hr
  have ht : ∑ e ∈ edgeCut G Sᶜ, x e = 1 := by rw [edgeCut_compl,h.tight]
  have hb : Weighted.Balanced s μ (fun i => edgeCut G S ∩ L i)
      t ν (fun j => edgeCut G S ∩ R j) := by
    intro f
    have hr' := hr.test (odd_compl T hT h.odd) ht f
    rw [edgeCut_compl] at hr'
    exact (hl.test h.odd h.tight f).trans hr'.symm
  obtain ⟨u,m,_,hu,hμ,hν⟩ := Weighted.sparse_coupling hb hl.pos hr.pos
  refine ⟨I × J,u,m,fun z => combine G S (L z.1) (R z.2),
    fun z hz => (hu z hz).2.2.1,?_,?_,?_⟩
  · simpa [hl.total] using hμ (fun _ => 1)
  · intro z hz
    obtain ⟨hi,hj,_,he⟩ := hu z hz
    exact combine_hits hT (hl.feasible _ hi) (hr.feasible _ hj) (hl.boundary h.odd h.tight hi) he
  · intro e
    by_cases hmem : first G e ∈ S
    · have hsum := hμ (fun i => if e ∈ L i then 1 else 0)
      simp only [mul_ite,mul_one,mul_zero] at hsum
      simpa only [mem_combine,ite_eq_left hmem] using hsum.trans (hl.marginal e)
    · have hsum := hν (fun j => if e ∈ R j then 1 else 0)
      simp only [mul_ite,mul_one,mul_zero] at hsum
      simpa only [mem_combine,ite_eq_right hmem] using hsum.trans (hr.marginal e)

end MAP.Join
