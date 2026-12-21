/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MinCut
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Recover a deficient shore from a failed cut test

Append a loop of weight v at each vertex v. The two endpoints of this
extra row always agree, so the row never contributes to a cut. Its
weight identifies the original vertex, and either endpoint records its
current image after contraction. At a failed phase we read off the
preimage of the deficient singleton.
-/

@[expose] public section
namespace MAP.Backend.WCut

open Finset Cslib.Complexity Turing.MultiTapeTM

def markVertices (G : WGraph) : WGraph :=
  (G.1,G.2 ++ G.1.map fun v => (v,v,v))

def runPhases (G : WGraph) (k : ℕ) : WGraph :=
  (phase k)^[G.1.length] G

def recoverShore (G : WGraph) (n : ℕ) : List ℕ :=
  ((G.2.drop n).filter fun e => decide (e.2.1 = (order G).headD 0)).map Prod.fst

/-- Return the names on one side of a violated cut when the test fails. -/
def witness (G : WGraph) (k : ℕ) : List ℕ :=
  recoverShore (runPhases (markVertices G) k) G.2.length

private def transport (f : ℕ → ℕ) (e : WEdge) : WEdge := (e.1,f e.2.1,f e.2.2)

private def Failure (G H : WGraph) (k : ℕ) : Prop :=
  (∃ f, H.2 = G.2.map (transport f) ∧ ∀ v ∈ H.1, v ∈ G.1 ∧ f v = v) ∧
  ∃ t ∈ H.1, ∃ s ∈ H.1, s ≠ t ∧ (order H).headD 0 = t ∧ capacity H.2 {t} < k

variable {G H : WGraph} {k t s : ℕ}

private theorem Failure.expand (h : Failure (contract G t s) H k) : Failure G H k := by
  obtain ⟨⟨f,hf,hs⟩,ht⟩ := h
  refine ⟨⟨f ∘ rename t s,?_,?_⟩,ht⟩
  · rw [hf,contract,List.map_map]
    rfl
  · intro v hv
    obtain ⟨hmem,he⟩ := hs v hv
    obtain ⟨hg,hn⟩ := (mem_contract_vertices _ _ _).mp hmem
    exact ⟨hg,by simpa only [Function.comp_apply,rename,ite_eq_right hn] using he⟩

private theorem failure_of_unsafe (h : WellFormed G) (hbad : ¬ SafeAt G k)
    (n : ℕ) (hn : G.1.length ≤ n) : Failure G ((phase k)^[n] G) k := by
  induction n generalizing G with
  | zero =>
    exact False.elim (hbad ((testCut_aux G k h 0 hn).mp (by
      have hv : G.1 = [] := List.eq_nil_of_length_eq_zero (by omega)
      have ho : order G = [] := List.eq_nil_of_subset_nil (hv ▸ order_subset G)
      simp [terminal,ho])))
  | succ n ih =>
    have ht : terminal G ≠ true := fun he => hbad (terminal_safe G k he)
    obtain ⟨t,s,l,ho⟩ : ∃ t s l, order G = t::s::l := by
      cases he : order G with
      | nil => simp [terminal,he] at ht
      | cons t ts =>
        cases ts with
        | nil => simp [terminal,he] at ht
        | cons s l => exact ⟨t,s,l,rfl⟩
    have hg := order_greedy G
    have hc := order_covers G
    rw [ho] at hg hc
    cases hg with
    | cons hmem hnmem _ hp =>
      have hs := hp.subset List.mem_cons_self
      have hne : s ≠ t := fun hst => hnmem (hst ▸ List.mem_cons_self)
      by_cases ok : k ≤ capacity G.2 {t}
      · have step : phase k G = contract G t s := by simp [phase,ht,ho,ok]
        rw [Function.iterate_succ_apply,step]
        have hd := (greedy_invariant G hp).pendant h hmem hnmem hc
        have hbad' : ¬ SafeAt (contract G t s) k :=
          fun hu => hbad ((safe_contract h hmem hs hne hd).mpr ⟨ok,hu⟩)
        have hlt : (contract G t s).1.length < G.1.length := contract_length_lt hmem
        exact (ih (h.contract hs hne) hbad' (by omega)).expand
      · have step : phase k G = G := by simp [phase,ht,ho,ok]
        rw [Function.iterate_fixed step]
        refine ⟨⟨id,?_,fun _ hv => ⟨hv,rfl⟩⟩,t,hmem,s,hs,hne,by simp [ho],lt_of_not_ge ok⟩
        exact (List.map_id _).symm

private theorem mark_wf (h : WellFormed G) : WellFormed (markVertices G) := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact h e he
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
  exact ⟨hv,hv⟩

private theorem mark_capacity (G : WGraph) (S : Finset ℕ) :
    capacity (markVertices G).2 S = capacity G.2 S := by
  simp [capacity,markVertices,List.map_map,Function.comp_def]

private theorem transport_capacity (h : WellFormed G) (f : ℕ → ℕ) (t : ℕ) :
    capacity (G.2.map (transport f)) {t} =
      capacity G.2 (G.1.toFinset.filter fun v => f v = t) := by
  rw [capacity,capacity,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  simp only [transport,Function.comp_apply,mem_singleton,mem_filter,List.mem_toFinset,
    (h e he).1,(h e he).2,true_and]
  congr 1

private theorem recover_spec {f : ℕ → ℕ} (he : H.2 = (markVertices G).2.map (transport f))
    (ht : (order H).headD 0 = t) :
    (recoverShore H G.2.length).toFinset = G.1.toFinset.filter fun v => f v = t := by
  have hd : H.2.drop G.2.length =
      G.1.map (fun v => (v,f v,f v)) := by
    rw [he,markVertices,List.map_append,List.map_map,List.drop_left' (by simp)]
    rfl
  ext v
  simp only [recoverShore,ht]
  simp [hd]

theorem witness_spec (G : WGraph) (k : ℕ) (h : WellFormed G) (hbad : ¬ SafeAt G k) :
    (witness G k).toFinset.Nonempty ∧ (witness G k).toFinset ⊂ G.1.toFinset ∧
      capacity G.2 (witness G k).toFinset < k := by
  have hm : ¬ SafeAt (markVertices G) k := by
    intro hs
    apply hbad
    intro S hn ht
    rw [← mark_capacity]
    exact hs S hn ht
  have fail : Failure (markVertices G) (runPhases (markVertices G) k) k :=
    failure_of_unsafe (mark_wf h) hm _ le_rfl
  obtain ⟨⟨f,he,hf⟩,t,ht,s,hs,hne,ho,hcap⟩ := fail
  obtain ⟨ht',hft⟩ := hf t ht
  obtain ⟨hs',hfs⟩ := hf s hs
  rw [witness,recover_spec he ho]
  refine ⟨⟨t,mem_filter.mpr ⟨List.mem_toFinset.mpr ht',hft⟩⟩,
    ⟨filter_subset _ _,fun hsub => hne (hfs.symm.trans
      (mem_filter.mp (hsub (List.mem_toFinset.mpr hs'))).2)⟩,?_⟩
  rw [he,transport_capacity (mark_wf h),mark_capacity] at hcap
  exact hcap

@[fun_prop] theorem markVertices_polytime :
    ComputableInPolyTime markVertices encWGraph encWGraph := by
  unfold markVertices
  fun_prop

@[fun_prop] theorem runPhases_polytime :
    ComputableInPolyTime (fun x : WGraph × ℕ => runPhases x.1 x.2)
      (encProd encWGraph encNat) encWGraph := by
  have g := ComputableInPolyTime.fst encWGraph encNat
  have k := ComputableInPolyTime.snd encWGraph encNat
  have n := (ComputableInPolyTime.length encNat (encL := encNames)).comp g.fst'
  have hg := g.polyBounded_length
  have b : PolyBounded (fun x => (encProd encWGraph encNat x).length)
      (fun x => envelope (encWGraph x.1).length) :=
    .add hg (.mul hg (.add (.mul (.const 2)
      (.add (.mul (.const 5) hg) (.const 2))) (.const 1)))
  exact ComputableInPolyTime.iterateWith (step := phase)
    k n g phase_polytime b
    (fun x i _ => (Bounded.iterate x.1 (phase x.2) (fun H => phase_bounded H x.2) i).length)

@[fun_prop] theorem witness_polytime :
    ComputableInPolyTime (fun x : WGraph × ℕ => witness x.1 x.2)
      (encProd encWGraph encNat) encNames := by
  unfold witness recoverShore
  fun_prop

end MAP.Backend.WCut
