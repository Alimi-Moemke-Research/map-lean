/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.AttachmentRows

/-!
# The oriented reduced graph of the attachment construction

The source has rank 0 and the sink has rank 3k+1. At each internal site
the ranks, in order, are vᵢ,wᵢ,uᵢ. We keep a subdivision vertex wᵢ even
at ordinary sites and on each of the rerouted links arriving at a pendant
port. Only a middle attachment uses wᵢ as a genuine junction.

Some rerouted links serve two roles in the description of the arcs. Using
a relation on the ranks ensures that they are never counted twice.
-/

@[expose] public section
namespace MAP.Attachment.Reduced

open Finset

def v (i : ℕ) := 3*i-2
def w (i : ℕ) := 3*i-1
def u (k i : ℕ) := min (3*i) (3*k+1)

/-- The choices at the two end levels are inert. -/
def site (k : ℕ) (s : ℕ → Choice) (i : ℕ) : Choice :=
  if 2 ≤ i ∧ i ≤ k then s (i-1) else .arm false 0

def right (a : Choice) : Bool := a.slot == 0 && a.port == 2
def pendant (a : Choice) : Bool := a.slot == 0 && a.port == 0

def back (k : ℕ) (s : ℕ → Choice) (i : ℕ) :=
  if right (site k s i) then u k (i-2) else v i

def branch (k : ℕ) (s : ℕ → Choice) (i : ℕ) :=
  if pendant (site k s i) then u k (i-2) else v i

def head (k : ℕ) (s : ℕ → Choice) (i : ℕ) :=
  if right (site k s (i+2)) then v (i+3)
  else if (site k s (i+2)).save then w (i+2) else u k (i+1)

inductive Arc (k : ℕ) (s : ℕ → Choice) : ℕ → ℕ → Prop where
  | spine (i : ℕ) (hi : i ≤ k) : Arc k s (back k s i) (v (i+1))
  | upper (i : ℕ) (hi : 1 ≤ i) (hk : i ≤ k) : Arc k s (branch k s i) (w i)
  | lower (i : ℕ) (hi : 1 ≤ i) (hk : i ≤ k) : Arc k s (w i) (u k i)
  | extra (i : ℕ) (hi : i ≤ k) : Arc k s (u k i) (head k s i)

variable {k : ℕ} {s : ℕ → Choice}

theorem back_le (k : ℕ) (s : ℕ → Choice) (i : ℕ) : back k s i ≤ v i := by
  unfold back u v
  split <;> omega

theorem branch_le (k : ℕ) (s : ℕ → Choice) (i : ℕ) : branch k s i ≤ v i := by
  unfold branch u v
  split <;> omega

theorem head_bounds {i : ℕ} (_hi : i ≤ k) (s : ℕ → Choice) :
    u k (i+1) ≤ head k s i ∧ head k s i ≤ 3*k+1 := by
  unfold head site
  split
  · unfold u v w
    split <;> [skip;split] <;> omega
  · simp [right,Choice.slot,Choice.save,u]

theorem increasing {a b : ℕ} (h : Arc k s a b) : a < b ∧ b ≤ 3*k+1 := by
  cases h with
  | spine i hi =>
    have := back_le k s i
    unfold v at *
    omega
  | upper i hi hk =>
    have := branch_le k s i
    unfold w v at *
    omega
  | lower i hi hk => unfold w u; omega
  | extra i hi =>
    have := head_bounds hi s
    unfold u at *
    omega

theorem rank_cases {i : ℕ} (h1 : 0 < i) (h2 : i ≤ 3*k+1) :
    (∃ j ≤ k, i = v (j+1)) ∨
    (∃ j, 1 ≤ j ∧ j ≤ k ∧ i = w j) ∨ (∃ j, 1 ≤ j ∧ j ≤ k ∧ i = u k j) := by
  unfold v w u
  by_cases h : i % 3 = 1
  · exact .inl ⟨i/3,by omega,by omega⟩
  by_cases h' : i % 3 = 2
  · exact .inr (.inl ⟨i/3+1,by omega,by omega,by omega⟩)
  exact .inr (.inr ⟨i/3,by omega,by omega,by omega⟩)

/-- Every threshold in the vertex order has two distinct crossing arcs. -/
theorem threshold (hk : 2 ≤ k) (s : ℕ → Choice) {i : ℕ}
    (h1 : 0 < i) (h2 : i ≤ 3*k+1) :
    ∃ a b c d, Arc k s a b ∧ Arc k s c d ∧ a < i ∧ i ≤ b ∧ c < i ∧ i ≤ d ∧
      (a ≠ c ∨ b ≠ d) := by
  rcases rank_cases h1 h2 with ⟨j,hj,rfl⟩|⟨j,hj,hk',rfl⟩|⟨j,hj,hk',rfl⟩
  · refine ⟨_,_,_,_,.spine j hj,.extra j hj,?_,le_rfl,?_,?_,?_⟩ <;>
      have hb := back_le k s j <;> have he := head_bounds hj s <;>
      unfold u v at * <;> omega
  · refine ⟨_,_,_,_,.spine j hk',.upper j hj hk',?_,?_,?_,le_rfl,?_⟩ <;>
      have hb := back_le k s j <;> have he := branch_le k s j <;>
      unfold w v at * <;> omega
  · refine ⟨_,_,_,_,.spine j hk',.lower j hj hk',?_,?_,?_,le_rfl,?_⟩ <;>
      have hb := back_le k s j <;> unfold w v u at * <;> omega

theorem pred {i : ℕ} (s : ℕ → Choice) (h1 : 0 < i) (h2 : i ≤ 3*k+1) :
    ∃ j, Arc k s j i := by
  rcases rank_cases h1 h2 with ⟨j,hj,rfl⟩|⟨j,hj,hk',rfl⟩|⟨j,hj,hk',rfl⟩
  · exact ⟨_,.spine j hj⟩
  · exact ⟨_,.upper j hj hk'⟩
  · exact ⟨_,.lower j hj hk'⟩

theorem succ {i : ℕ} (s : ℕ → Choice) (h2 : i < 3*k+1) : ∃ j, Arc k s i j := by
  by_cases h : i = 0
  · have h0 : 0 = u k 0 := by simp [u]
    rw [h,h0]
    exact ⟨_,.extra 0 (Nat.zero_le _)⟩
  rcases rank_cases (by omega : 0 < i) h2.le with ⟨j,hj,rfl⟩|⟨j,hj,hk',rfl⟩|⟨j,hj,hk',rfl⟩
  · have hu : j+1 ≤ k := by unfold v at h2; omega
    by_cases hr : right (site k s (j+1))
    · have hp : ¬pendant (site k s (j+1)) := by
        simp [right] at hr
        simp [pendant,hr.2]
      exact ⟨_,by simpa only [branch,ite_eq_right hp] using Arc.upper (s := s) (j+1) (by omega) hu⟩
    · exact ⟨_,by simpa only [back,ite_eq_right hr] using Arc.spine (s := s) (j+1) hu⟩
  · exact ⟨_,.lower j hj hk'⟩
  · exact ⟨_,.extra j hk'⟩


/-- For every nontrivial shore, the purchased reduced graph has two
distinct crossing edges. A hypothetical unique crossing would separate
the first vertex of the opposite color from all its predecessors and
force the whole suffix to have one color. -/
theorem two_crossings (hk : 2 ≤ k) (s : ℕ → Choice) (S : ℕ → Bool)
    (hne : ∃ i ≤ 3*k+1, S i ≠ S 0) :
    ∃ a b c d, Arc k s a b ∧ Arc k s c d ∧ S a ≠ S b ∧ S c ≠ S d ∧
      (a ≠ c ∨ b ≠ d) := by
  let t := Nat.find hne
  have ht := Nat.find_spec hne
  change t ≤ 3*k+1 ∧ S t ≠ S 0 at ht
  have hpos : 0 < t := Nat.pos_of_ne_zero (fun he => ht.2 (congrArg S he))
  have before (j : ℕ) (hj : j < t) : S j = S 0 :=
    by_contra fun h => (Nat.find_min hne hj) ⟨by omega,h⟩
  obtain ⟨r,hr⟩ := pred s hpos ht.1
  have hrt : S r ≠ S t := by rw [before r (increasing hr).1]; exact Ne.symm ht.2
  by_cases other : ∃ i j, t ≤ i ∧ Arc k s i j ∧ S i ≠ S j
  · obtain ⟨i,j,hi,ha,hb⟩ := other
    exact ⟨_,_,_,_,hr,ha,hrt,hb,Or.inl (ne_of_lt ((increasing hr).1.trans_le hi))⟩
  have constant (n : ℕ) (hn : n ≤ 3*k+1) (hm : t ≤ n) : S n = S (3*k+1) := by
    generalize hd : 3*k+1-n = l
    induction l using Nat.strong_induction_on generalizing n with
    | ind l ih =>
      by_cases last : n = 3*k+1
      · rw [last]
      obtain ⟨j,hj⟩ := succ s (by omega : n < 3*k+1)
      obtain ⟨ha,hb⟩ := increasing hj
      have step : S n = S j := by_contra fun h => other ⟨_,_,hm,hj,h⟩
      exact step.trans (ih (3*k+1-j) (by omega) j hb (by omega) rfl)
  have cross (i j : ℕ) (h : Arc k s i j) (hi : i < t) (hj : t ≤ j) :
      S i ≠ S j := by
    rw [before i hi,constant _ (increasing h).2 hj,← constant t ht.1 le_rfl]
    exact Ne.symm ht.2
  obtain ⟨a,b,c,d,ha,hc,ha',hb',hc',hd',hne'⟩ := threshold hk s hpos ht.1
  exact ⟨_,_,_,_,ha,hc,cross _ _ ha ha' hb',cross _ _ hc hc' hd',hne'⟩

end MAP.Attachment.Reduced
