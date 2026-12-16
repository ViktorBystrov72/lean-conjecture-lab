module

public import ConjectureLab.CollatzQuarterMoves

/-!
# A packing formula for variable jump lengths

For a terminal date t the number of compulsory windows is n=t-L
with truncated subtraction. A route stops at a landing from which
the terminal date is within L. Each change of center costs one cut.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Quarter

open Finset

noncomputable section

variable {x L s i j n k m v : ℕ} {H C : ℝ}

/-- A chain starting at s, charging its landing dates to one center. -/
inductive Chain (x L : ℕ) (H C : ℝ) : ℕ → ℕ → Prop where
  | nil (s : ℕ) : Chain x L H C s s
  | step {s j m : ℕ} (l : s < j) (r : j ≤ s+L) (f : Fits x j H C)
    (tail : Chain x L H C j m) : Chain x L H C s m

theorem Chain.windows (d : Chain x L H C s m) :
    ∀ i, s ≤ i → i < m → Accept x L H i C := by
  induction d with
  | nil => exact fun i l r => False.elim (by omega)
  | @step s j m l r f _ ih =>
    intro i u w
    rcases lt_or_ge i j with e|e
    · exact ⟨j,mem_Icc.mpr ⟨by omega,by omega⟩,f⟩
    exact ih _ e w

/-- The chain ends at or just after n. -/
theorem chain_exists (p : 0 < L) (a : s ≤ n)
    (f : ∀ i, s ≤ i → i < n → Accept x L H i C) :
    ∃ m, n ≤ m ∧ m < n+L ∧ Chain x L H C s m := by
  suffices aux : ∀ b s, n ≤ s+b → s < n+L →
      (∀ i, s ≤ i → i < n → Accept x L H i C) →
      ∃ m, n ≤ m ∧ m < n+L ∧ Chain x L H C s m from
    aux n s (by omega) (by omega) f
  intro b
  induction b with
  | zero => exact fun s h u _ => ⟨s,by omega,u,.nil s⟩
  | succ b ih =>
    intro s h u g
    rcases lt_or_ge s n with l|l
    · obtain ⟨j,t,c⟩ := g s le_rfl l
      obtain ⟨v,w⟩ := mem_Icc.mp t
      obtain ⟨m,b₁,b₂,d⟩ := ih j (by omega) (by omega)
        (fun i a => g i (by omega))
      exact ⟨m,b₁,b₂,.step (by omega) w c d⟩
    exact ⟨s,l,u,.nil s⟩

theorem chain_to_cut (p : 0 < L) (a : s ≤ n)
    (f : ∀ i, s ≤ i → i < n → Accept x L H i C)
    (bad : ¬ Accept x L H n C) : Chain x L H C s n := by
  obtain ⟨m,l,_,d⟩ := chain_exists p a f
  rcases l.eq_or_lt with rfl|e
  · exact d
  exact (bad (d.windows _ a e)).elim

/-- n is the number of window indices. No center is needed at the terminal. -/
inductive Route (x L n : ℕ) (H : ℝ) : ℕ → ℕ → Prop where
  | finish {s m : ℕ} {C : ℝ} (l : n ≤ m) (r : m < n+L)
    (last : Chain x L H C s m) : Route x L n H s 0
  | change {s j k : ℕ} {C : ℝ} (l : s < j) (r : j < n)
    (part : Chain x L H C s j) (tail : Route x L n H j k) : Route x L n H s (k+1)

theorem Route.plan (r : Route x L n H s k) : Plan (Clash x L H) n s k := by
  have clean {i j m : ℕ} {D : ℝ} (e : j ≤ m) (c : Chain x L H D i m) :
      Clean (Clash x L H) i j := by
    intro a b u v w bad
    exact bad ⟨D,c.windows a u (v.trans_le (w.le.trans e)),
      c.windows b (u.trans v.le) (w.trans_le e)⟩
  induction r with
  | finish l _ c => exact .done (clean l c)
  | change l r c _ ih => exact .cut l r (clean le_rfl c) ih

theorem Greedy.route (g : Greedy (Clash x L H) n s k)
    (h : 3/5 ≤ H) (p : 0 < L) (a : s ≤ n) : Route x L n H s k := by
  induction g with
  | done ok =>
    obtain ⟨C,f⟩ := (window_clean h p).mp ok
    obtain ⟨m,l,r,d⟩ := chain_exists p a f
    exact .finish l r d
  | @cut s i j k l m r ok bad _ ih =>
    obtain ⟨C,f⟩ := (window_clean h p).mp ok
    have b : ¬ Accept x L H j C := fun z => bad ⟨C,f _ l m,z⟩
    exact .change (l.trans_lt m) r (chain_to_cut p (l.trans m.le) f b) (ih r.le)

/-- Number of center changes equals the maximum number of disjoint
conflicting window pairs. Both extrema are attained. -/
theorem optimal_route (x n : ℕ) (h : 3/5 ≤ H) (p : 0 < L) :
    ∃ k, Route x L n H 0 k ∧ Packing (Clash x L H) n 0 k ∧
      (∀ v, Route x L n H 0 v → k ≤ v) ∧
      (∀ v, Packing (Clash x L H) n 0 v → v ≤ k) := by
  obtain ⟨k,g⟩ := greedy_exists (Clash x L H) n 0
  exact ⟨k,g.route h p (Nat.zero_le n),g.certificate.2,
    fun _ e => g.minimum e.plan,fun _ e => g.maximum e⟩

end
end ConjectureLab.Collatz.Quarter
