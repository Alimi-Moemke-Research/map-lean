/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Spec
import MAP.EvenCuts
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Toughness after projecting vertices and discarding links

A projection may identify vertices of the input graph. Only paid labels
may be discarded. At each projected vertex, bound the retained singleton
mass by two plus a nonnegative slack. If the total slack plus twice the
discarded mass is less than two, deleting any nonempty set of projected
vertices leaves at most as many components as vertices deleted.
-/

@[expose] public section
namespace MAP.ForestToughness

open Finset Cslib.Multigraph Cslib.WeightedCut

variable {V F E W C I J : Type}

/-- Adjacency in the projected graph. Projected loops are dropped.
Only connectivity uses simple edges. The cut counts still use labels. -/
def projected (G : Network V F E) (π : V → W) (P : Finset E) : SimpleGraph W where
  Adj u v := u ≠ v ∧ ((∃ f, Sym2.map π (G.free f) = s(u,v)) ∨
    (∃ e ∈ P, Sym2.map π (G.paid e) = s(u,v)))
  symm := by
    constructor
    rintro u v ⟨hne,hl⟩
    exact ⟨hne.symm, by rw [Sym2.eq_swap (a := v) (b := u)]; exact hl⟩
  loopless := by exact ⟨fun u h => h.1 rfl⟩

variable [Fintype V] [DecidableEq V] [DecidableEq W]

/-- Lift a projected vertex to its original fiber. -/
def fiber (π : V → W) (w : W) : Finset V := univ.filter (fun v => π v = w)

omit [DecidableEq V] in
@[simp] theorem mem_fiber {π : V → W} {w : W} {v : V} :
    v ∈ fiber π w ↔ π v = w := by simp [fiber]

section Counting

variable [Fintype I] [DecidableEq I]

/-- How many of a family of cuts does a label cross? -/
private def hits (L : Finset J) (A : J → Finset V) (ends : I → Sym2 V) (e : I) :=
  L.filter fun j => e ∈ edgeCut ends (A j)

private theorem sum_hits (L : Finset J) (A : J → Finset V) (ends : I → Sym2 V)
    (x : I → ℝ) :
    (∑ j ∈ L, ∑ e ∈ edgeCut ends (A j), x e) =
      ∑ e, ((hits L A ends e).card : ℝ) * x e := by
  have hr (j : J) : (∑ e ∈ edgeCut ends (A j), x e) =
      ∑ e, if e ∈ edgeCut ends (A j) then x e else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  simp_rw [hr]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  rfl

variable [Fintype C] [DecidableEq C]

/-- Nondeleted vertices are colored by their component. -/
private def part (π : V → W) (color : W → Option C) (i : C) : Finset V :=
  univ.filter (fun v => color (π v) = some i)

omit [DecidableEq V] [DecidableEq W] [Fintype C] in
@[simp] private theorem mem_part {π : V → W} {color : W → Option C} {v : V} {i : C} :
    v ∈ part π color i ↔ color (π v) = some i := by simp [part]

omit [DecidableEq W] in
/-- Even a discarded label meets at most two component boundaries. -/
private theorem at_most_two (π : V → W) (color : W → Option C)
    (ends : I → Sym2 V) (e : I) :
    (hits univ (part π color) ends e).card ≤ 2 := by
  obtain ⟨u,v,he⟩ : ∃ u v, ends e = s(u,v) := by
    obtain ⟨u,v⟩ := ends e
    exact ⟨u,v,rfl⟩
  let emb : C ↪ Option C := ⟨some, fun _ _ h => Option.some.inj h⟩
  have hsub : (hits univ (part π color) ends e).map emb ⊆
      ({color (π u),color (π v)} : Finset (Option C)) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    have hc := (mem_filter.mp hj).2
    rw [MAP.EvenCuts.mem_cut_of_eq he] at hc
    rcases hc with h | h
    · exact mem_insert.mpr (.inl (mem_part.mp h.1).symm)
    · exact mem_insert.mpr (.inr (mem_singleton.mpr (mem_part.mp h.1).symm))
  rw [← card_map (s := hits univ (part π color) ends e) emb]
  refine (card_le_card hsub).trans ?_
  exact (card_insert_le _ _).trans (by simp)

/-- A retained label leaving a component has its other end in the
separator. No other component boundary can charge it. -/
private theorem charged_to_separator (π : V → W) (S : Finset W) (color : W → Option C)
    (hs : ∀ w, color w = none ↔ w ∈ S) (ends : I → Sym2 V) (e : I)
    (hadj : ∀ u v, ends e = s(u,v) → π u ∉ S → π v ∉ S →
      color (π u) = color (π v)) :
    (hits univ (part π color) ends e).card ≤ (hits S (fiber π) ends e).card := by
  rcases (hits univ (part π color) ends e).eq_empty_or_nonempty with h | ⟨i,hi⟩
  · rw [h,card_empty]; exact Nat.zero_le _
  obtain ⟨u,hu,v,hv,he⟩ := mem_edgeCut.mp (mem_filter.mp hi).2
  have hu' := mem_part.mp hu
  have hnu : π u ∉ S := fun h => by rw [(hs _).mpr h] at hu'; contradiction
  have hsv : π v ∈ S := by
    by_contra hn
    exact (mem_compl.mp hv) (mem_part.mpr ((hadj u v he hnu hn).symm.trans hu'))
  have hv' := (hs _).mpr hsv
  have hle : (hits univ (part π color) ends e).card ≤ 1 := by
    refine (card_le_card (t := {i}) ?_).trans (by simp)
    intro j hj
    have hc := (mem_filter.mp hj).2
    rw [MAP.EvenCuts.mem_cut_of_eq he] at hc
    rcases hc with h | h
    · exact mem_singleton.mpr (Option.some.inj ((mem_part.mp h.1).symm.trans hu'))
    · have hbad := mem_part.mp h.1
      rw [hv'] at hbad
      contradiction
  apply hle.trans
  refine card_pos.mpr ⟨π v,mem_filter.mpr ⟨hsv,?_⟩⟩
  rw [MAP.EvenCuts.mem_cut_of_eq he]
  exact .inr ⟨mem_fiber.mpr rfl,fun h => hnu ((mem_fiber.mp h).symm ▸ hsv)⟩

/-- Summing over the disjoint pieces charges each retained edge to a
separator vertex and each discarded edge at most twice. -/
private theorem piece_sum (π : V → W) (S : Finset W) (color : W → Option C)
    (hs : ∀ w, color w = none ↔ w ∈ S) (ends : I → Sym2 V)
    (P : Finset I) (x : I → ℝ) (hx : ∀ e, 0 ≤ x e)
    (hadj : ∀ e ∈ P, ∀ u v, ends e = s(u,v) → π u ∉ S → π v ∉ S →
      color (π u) = color (π v)) :
    (∑ i, ∑ e ∈ edgeCut ends (part π color i), x e) ≤
      (∑ w ∈ S, ∑ e ∈ edgeCut ends (fiber π w), if e ∈ P then x e else 0) +
      2 * ∑ e ∈ univ \ P, x e := by
  have hd : (∑ e ∈ univ \ P, x e) = ∑ e, if e ∈ P then 0 else x e := by
    simp only [← filter_notMem_eq_sdiff,sum_filter,ite_not]
  rw [sum_hits,sum_hits S (fiber π) ends (fun e => if e ∈ P then x e else 0),
    hd,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  by_cases h : e ∈ P
  · simp only [h,ite_true,mul_zero,add_zero]
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (charged_to_separator π S color hs ends e (hadj e h))) (hx e)
  · simp only [h,ite_false,mul_zero,zero_add]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast at_most_two π color ends e) (hx e)

end Counting

variable [Fintype F] [Fintype E] [Fintype W] [DecidableEq E]
  (G : Network V F E) (x : E → ℝ) (π : V → W) (P : Finset E)

/-- The retained cut capacity at one projected vertex. -/
noncomputable def retainedDegree (w : W) : ℝ :=
  ((edgeCut G.free (fiber π w)).card : ℝ) +
    ∑ e ∈ edgeCut G.paid (fiber π w), if e ∈ P then x e else 0

/-- Count components, or any partition into nonempty pieces with no
projected edge between distinct pieces. The separator has color none. -/
theorem piece_bound [Fintype C] [DecidableEq C]
    (hx : G.LPFeasible x) (hπ : Function.Surjective π)
    (s : W → ℝ) (hs : ∀ w, 0 ≤ s w)
    (hd : ∀ w, retainedDegree G x π P w ≤ 2 + s w)
    (hb : (∑ w, s w) + 2 * (∑ e ∈ univ \ P, x e) < 2)
    (S : Finset W) (hS : S.Nonempty) (color : W → Option C)
    (hsep : ∀ w, color w = none ↔ w ∈ S)
    (hfull : ∀ i, ∃ w, color w = some i)
    (hadj : ∀ u v, (projected G π P).Adj u v → u ∉ S → v ∉ S → color u = color v) :
    Fintype.card C ≤ S.card := by
  classical
  have hpart (i : C) : IsNonTrivialCut (part π color i) := by
    obtain ⟨w,hw⟩ := hfull i
    obtain ⟨u,hu⟩ := hπ w
    refine ⟨⟨u,mem_part.mpr (hu ▸ hw)⟩,?_⟩
    obtain ⟨t,ht⟩ := hS
    obtain ⟨v,hv⟩ := hπ t
    intro he
    have hh := mem_part.mp (show v ∈ part π color i by rw [he]; exact mem_univ _)
    rw [hv,(hsep t).mpr ht] at hh
    contradiction
  have hfree := piece_sum π S color hsep G.free univ (fun _ => (1 : ℝ))
    (fun _ => zero_le_one) (by
      intro f _ u v h hu hv
      by_cases he : π u = π v
      · rw [he]
      exact hadj _ _ ⟨he,.inl ⟨f,by rw [h,Sym2.map_mk]⟩⟩ hu hv)
  simp only [mem_univ,ite_true,sum_const,nsmul_eq_mul,mul_one,sdiff_self,
    bot_eq_empty,card_empty,Nat.cast_zero,mul_zero,add_zero] at hfree
  have hpaid := piece_sum π S color hsep G.paid P x (fun e => (hx.1 e).1) (by
      intro e he u v h hu hv
      by_cases hne : π u = π v
      · rw [hne]
      exact hadj _ _ ⟨hne,.inr ⟨e,he,by rw [h,Sym2.map_mk]⟩⟩ hu hv)
  have hlo := sum_le_sum (s := univ) (fun i _ => hx.2 _ (hpart i))
  rw [sum_const,card_univ,nsmul_eq_mul,sum_add_distrib] at hlo
  have hhi := sum_le_sum (s := S) fun w _ => hd w
  simp only [retainedDegree,sum_add_distrib,sum_const,nsmul_eq_mul] at hhi
  have hlt : (Fintype.card C : ℝ) < (S.card : ℝ) + 1 := by
    linarith only [hlo,hfree,hpaid,hhi,hb,sum_le_univ_sum_of_nonneg (s := S) hs]
  have hn : Fintype.card C < S.card + 1 := by exact_mod_cast hlt
  exact Nat.le_of_lt_succ hn

/-- The projected graph is 1-tough. The hypothesis on the discarded mass
and the slack is global, independent of the chosen separator. -/
theorem projected_tough (hx : G.LPFeasible x) (hπ : Function.Surjective π)
    (s : W → ℝ) (hs : ∀ w, 0 ≤ s w)
    (hd : ∀ w, retainedDegree G x π P w ≤ 2 + s w)
    (hb : (∑ w, s w) + 2 * (∑ e ∈ univ \ P, x e) < 2)
    (S : Finset W) (hS : S.Nonempty) :
    Nat.card ((projected G π P).induce {w | w ∉ S}).ConnectedComponent ≤ S.card := by
  classical
  let H := (projected G π P).induce {w | w ∉ S}
  let : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let color : W → Option H.ConnectedComponent :=
    fun w => if h : w ∈ S then none else some (H.connectedComponentMk ⟨w,h⟩)
  change Nat.card H.ConnectedComponent ≤ _
  rw [Nat.card_eq_fintype_card]
  refine piece_bound G x π P hx hπ s hs hd hb S hS color ?_ ?_ ?_
  · intro w
    by_cases h : w ∈ S <;> simp [color,h]
  · intro i
    induction i using SimpleGraph.ConnectedComponent.ind with
    | _ v =>
      exact ⟨v.val,by simp [color,show v.val ∉ S from v.property]⟩
  · intro u v huv hu hv
    have hadj : H.Adj ⟨u,hu⟩ ⟨v,hv⟩ := SimpleGraph.induce_adj.mpr huv
    simp only [color,dite_eq_right hu,dite_eq_right hv]
    exact congrArg some (SimpleGraph.ConnectedComponent.sound hadj.reachable)

private theorem cut_projection [Fintype I] (ends : I → Sym2 V) (T : Finset W) :
    edgeCut (Sym2.map π ∘ ends) T =
      edgeCut ends (univ.filter fun v => π v ∈ T) := by
  ext i
  obtain ⟨u,v,he⟩ : ∃ u v, ends i = s(u,v) := by
    obtain ⟨u,v⟩ := ends i
    exact ⟨u,v,rfl⟩
  have hp : (Sym2.map π ∘ ends) i = s(π u,π v) := by
    rw [Function.comp_apply,he,Sym2.map_mk]
  simp only [MAP.EvenCuts.mem_cut_of_eq hp,MAP.EvenCuts.mem_cut_of_eq he,
    mem_filter,mem_univ,true_and]

/-- Independently of the degree bound, loss of strictly less than one unit
of paid mass preserves two distinct labels on every projected cut. -/
theorem projected_feasible (hx : G.LPFeasible x) (hπ : Function.Surjective π)
    (hb : (∑ e ∈ univ \ P, x e) < 1)
    (T : Finset W) (ht : IsNonTrivialCut T) :
    2 ≤ (edgeCut (Sym2.map π ∘ G.free) T).card +
      (edgeCut (Sym2.map π ∘ G.paid) T ∩ P).card := by
  let A := univ.filter (fun v => π v ∈ T)
  have ha : IsNonTrivialCut A := by
    obtain ⟨w,hw⟩ := ht.1
    obtain ⟨u,rfl⟩ := hπ w
    refine ⟨⟨u,mem_filter.mpr ⟨mem_univ _,hw⟩⟩,fun h => ht.2 ?_⟩
    refine eq_univ_of_forall fun w => ?_
    obtain ⟨v,rfl⟩ := hπ w
    exact (mem_filter.mp (show v ∈ A by rw [h]; exact mem_univ _)).2
  rw [cut_projection π G.free,cut_projection π G.paid]
  let L := edgeCut G.paid A
  have hr : ∑ e ∈ L ∩ P, x e ≤ ((L ∩ P).card : ℝ) := by
    calc
      _ ≤ ∑ _e ∈ L ∩ P, (1 : ℝ) := sum_le_sum fun e _ => (hx.1 e).2
      _ = _ := by simp
  have hd : (∑ e ∈ L \ P, x e) ≤ ∑ e ∈ univ \ P, x e :=
    sum_le_sum_of_subset_of_nonneg
      (fun e he => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp he).2⟩)
      fun e _ _ => (hx.1 e).1
  have hsum : (∑ e ∈ L \ P, x e) + ∑ e ∈ L ∩ P, x e = ∑ e ∈ L, x e := by
    rw [sdiff_eq_filter,← filter_mem_eq_inter,add_comm]
    exact sum_filter_add_sum_filter_not L (fun e => e ∈ P) x
  have hlt : (1 : ℝ) < ((edgeCut G.free A).card : ℝ) + (L ∩ P).card := by
    have hh := hx.2 A ha
    change 2 ≤ ((edgeCut G.free A).card : ℝ) + ∑ e ∈ L, x e at hh
    linarith only [hh,hsum,hd,hr,hb]
  have hn : 1 < (edgeCut G.free A).card + (L ∩ P).card := by exact_mod_cast hlt
  exact hn

/-! ## Suppressing interior vertices of free paths -/

/-- Each nonempty proper subset of the fiber has a free neighbor in its
complement in that fiber. This works both for suppressing the interiors
of paths and for contracting all free components. -/
def ConnectedFibers : Prop :=
  ∀ w, ∀ T ⊂ fiber π w, T.Nonempty →
    ∃ f, ∃ u ∈ fiber π w, u ∉ T ∧ ∃ v ∈ T, G.free f = s(u,v)

open MAP.EvenCuts

omit [Fintype W] [Fintype E] [DecidableEq E] in
/-- Growing a connected set by one vertex adds at least one internal
edge, so the sum of singleton degrees minus the boundary grows by two. -/
private theorem free_budget (hπ : Function.Surjective π) (hc : ConnectedFibers G π)
    (w : W) :
    (edgeCut G.free (fiber π w)).card + 2 * (fiber π w).card ≤
      2 + ∑ v ∈ fiber π w, (edgeCut G.free {v}).card := by
  classical
  let good := (fiber π w).powerset.filter fun T =>
    T.Nonempty ∧ (edgeCut G.free T).card + 2 * T.card ≤
      2 + ∑ v ∈ T, (edgeCut G.free {v}).card
  have hn : good.Nonempty := by
    obtain ⟨v,hv⟩ := hπ w
    refine ⟨{v},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr (mem_fiber.mpr hv)),
      singleton_nonempty _,?_⟩⟩
    rw [card_singleton,sum_singleton]
    omega
  obtain ⟨T,ht,hmax⟩ := exists_max_image good card hn
  obtain ⟨hsub,hne,hb⟩ := mem_filter.mp ht
  have htf := mem_powerset.mp hsub
  by_cases he : T = fiber π w
  · rw [← he]
    exact hb
  obtain ⟨f,u,hu,hut,v,hv,hf⟩ := hc w T (Finset.ssubset_iff_subset_ne.mpr ⟨htf,he⟩) hne
  have h1 := cap_split G.free (fun _ => 1) (disjoint_singleton_left.mpr hut)
  have h2 := weight_le_between (fun _ => 1)
    ((mem_links G.free (S := {u}) (T := T)).mpr ⟨u,mem_singleton_self _,v,hv,hf⟩)
  simp only [cap,sum_const,smul_eq_mul,mul_one,singleton_union] at h1
  have his : insert u T ∈ good := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hu htf), insert_nonempty _ _,?_⟩
    rw [card_insert_of_notMem hut,sum_insert hut]
    omega
  have := hmax _ his
  rw [card_insert_of_notMem hut] at this
  omega

/-- All links that have no incidence at a vertex of the designated set D. -/
def avoiding (D : Finset V) : Finset E :=
  univ.filter fun e => ∀ v ∈ D, e ∉ edgeCut G.paid {v}

omit [Fintype F] in
@[simp] theorem mem_avoiding {D : Finset V} {e : E} :
    e ∈ avoiding G D ↔ ∀ v ∈ D, e ∉ edgeCut G.paid {v} := by
  simp [avoiding]

private theorem incidence_charge (hx : G.LPFeasible x) (A : Finset V) (K : Finset E)
    (hk : ∀ e ∈ K, ∃ v ∈ A, e ∈ edgeCut G.paid {v}) :
    (∑ e ∈ K, x e) ≤ ∑ v ∈ A, ∑ e ∈ edgeCut G.paid {v}, x e := by
  rw [sum_hits A (fun v => {v}) G.paid x]
  calc
    _ ≤ ∑ e ∈ K, ((hits A (fun v => {v}) G.paid e).card : ℝ) * x e := by
      refine sum_le_sum fun e he => ?_
      obtain ⟨v,hv,h⟩ := hk e he
      have hpos : 1 ≤ (hits A (fun v => {v}) G.paid e).card :=
        card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,h⟩⟩
      exact le_mul_of_one_le_left (hx.1 e).1 (by exact_mod_cast hpos)
    _ ≤ _ := sum_le_univ_sum_of_nonneg fun e => mul_nonneg (Nat.cast_nonneg _) (hx.1 e).1

private noncomputable def saved (D : Finset V) (v : V) : ℝ :=
  if v ∈ D then 0 else G.excess x v

omit [Fintype W] in
private theorem suppression_degree (hπ : Function.Surjective π) (hc : ConnectedFibers G π)
    (hx : G.LPFeasible x) (D : Finset V)
    (hD : ∀ v ∈ D, (edgeCut G.free {v}).card = 2) (w : W) :
    retainedDegree G x π (avoiding G D) w ≤ 2 + ∑ v ∈ fiber π w, saved G x D v := by
  have hp := incidence_charge G x hx (fiber π w \ D)
    (edgeCut G.paid (fiber π w) ∩ avoiding G D) (by
      intro e he
      obtain ⟨hcut,hm⟩ := mem_inter.mp he
      obtain ⟨u,hu,v,hv,heq⟩ := mem_edgeCut.mp hcut
      have hne : v ≠ u := fun h => (mem_compl.mp hv) (h.symm ▸ hu)
      have hi : e ∈ edgeCut G.paid {u} :=
        (mem_cut_of_eq heq).mpr (.inl ⟨mem_singleton_self _,fun h => hne (mem_singleton.mp h)⟩)
      exact ⟨u,mem_sdiff.mpr ⟨hu,fun h => (mem_avoiding G).mp hm u h hi⟩,hi⟩)
  have hv (v : V) :
      ((edgeCut G.free {v}).card : ℝ) +
      (if v ∉ D then ∑ e ∈ edgeCut G.paid {v}, x e else 0) = 2 + saved G x D v := by
    by_cases h : v ∈ D
    · simp [saved,h,hD v h]
    · simp [saved,h,Network.excess]
  have hid := sum_congr (s₁ := fiber π w) rfl (fun v _ => hv v)
  simp only [sum_add_distrib,← sum_filter,filter_notMem_eq_sdiff,sum_const,nsmul_eq_mul] at hid
  have hf : ((edgeCut G.free (fiber π w)).card : ℝ) + 2 * (fiber π w).card ≤
      2 + ∑ v ∈ fiber π w, ((edgeCut G.free {v}).card : ℝ) := by
    exact_mod_cast free_budget G π hπ hc w
  unfold retainedDegree
  rw [← sum_filter, filter_mem_eq_inter]
  linarith only [hf,hid,hp]

/-- The vertices of free degree two. -/
def interiors : Finset V := univ.filter fun v => (edgeCut G.free {v}).card = 2

omit [DecidableEq E] in
/-- Fewer than one unit of total singleton slack rules out branching. -/
theorem degree_le_two (n : 2 ≤ Fintype.card V) (hx : G.LPFeasible x)
    (ht : ∑ e, x e < (Fintype.card V : ℝ) - Fintype.card F + 1/2) (v : V) :
    (edgeCut G.free {v}).card ≤ 2 := by
  have hh := single_le_sum (f := G.excess x) (fun u _ => G.excess_nonneg n hx.2 u)
    (mem_univ v)
  rw [G.sum_excess,Network.excess] at hh
  have hp := sum_nonneg (s := edgeCut G.paid {v}) fun e _ => (hx.1 e).1
  have he : ((edgeCut G.free {v}).card : ℝ) < 3 := by linarith only [hh,hp,ht]
  have hn : (edgeCut G.free {v}).card < 3 := by exact_mod_cast he
  omega

/-- Charge every discarded link to at least one of its two endpoints.
The total mass it consumes is unavailable for excess at other vertices. -/
private theorem discarded_charge (hx : G.LPFeasible x) (D : Finset V)
    (hD : ∀ v ∈ D, (edgeCut G.free {v}).card = 2) :
    (∑ e ∈ univ \ avoiding G D, x e) + (∑ v, saved G x D v) ≤ ∑ v, G.excess x v := by
  have hh := incidence_charge G x hx D (univ \ avoiding G D) (by
    intro e he
    have hm := (mem_sdiff.mp he).2
    rw [mem_avoiding] at hm
    push Not at hm
    exact hm)
  have hc : (∑ v ∈ D, ∑ e ∈ edgeCut G.paid {v}, x e) =
      ∑ v ∈ D, G.excess x v := by
    refine sum_congr rfl fun v hv => ?_
    simp [Network.excess,hD v hv]
  have hs : (∑ v, saved G x D v) = ∑ v ∈ univ \ D, G.excess x v := by
    simp only [saved,sdiff_eq_filter,sum_filter,ite_not]
  rw [hc] at hh
  rw [hs,add_comm]
  exact (add_le_add_right hh _).trans_eq (sum_sdiff (subset_univ D))

/-- Let the vertex map contract connected free sets. This covers both
choosing an endpoint for each suppressed path interior and passing to
the block graph. If the LP value is less than |V| - |F| + 1/2, delete
every paid link meeting a degree-two vertex. The result retains two
labels per cut and its underlying simple graph is 1-tough. -/
theorem suppression (n : 2 ≤ Fintype.card V) (hx : G.LPFeasible x)
    (ht : ∑ e, x e < (Fintype.card V : ℝ) - Fintype.card F + 1/2)
    (hπ : Function.Surjective π) (hc : ConnectedFibers G π) :
    (∀ v, (edgeCut G.free {v}).card ≤ 2) ∧
    (∀ T : Finset W, IsNonTrivialCut T →
      2 ≤ (edgeCut (Sym2.map π ∘ G.free) T).card +
        (edgeCut (Sym2.map π ∘ G.paid) T ∩ avoiding G (interiors G)).card) ∧
    (∀ S : Finset W, S.Nonempty →
      Nat.card ((projected G π (avoiding G (interiors G))).induce
        {w | w ∉ S}).ConnectedComponent ≤ S.card) := by
  let D := interiors G
  have hD (v) (hv : v ∈ D) := (mem_filter.mp hv).2
  have hs (v) : 0 ≤ saved G x D v := by
    unfold saved
    split
    · exact le_rfl
    · exact G.excess_nonneg n hx.2 _
  have hh := discarded_charge G x hx D hD
  rw [G.sum_excess] at hh
  have hb : (∑ e ∈ univ \ avoiding G D, x e) < 1 := by
    linarith only [ht,hh,sum_nonneg (s := univ) (fun v _ => hs v)]
  refine ⟨degree_le_two G x n hx ht,projected_feasible G x π _ hx hπ hb,
    projected_tough G x π _ hx hπ (fun w => ∑ v ∈ fiber π w, saved G x D v)
      (fun _ => sum_nonneg fun v _ => hs v)
      (suppression_degree G x π hπ hc hx D hD) ?_⟩
  unfold fiber
  rw [sum_fiberwise]
  linarith only [ht,hh,hb]

end MAP.ForestToughness
