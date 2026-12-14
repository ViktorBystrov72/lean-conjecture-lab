module

public import ConjectureLab.CollatzTritBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An unconditional horizon for large realizations and nontrivial cycles
-/

@[expose] public section
namespace ConjectureLab.Collatz.LeadTrit

open Filter Finset Delays Rounding

noncomputable section

variable {x y t d s i k m n : ℕ}

open Real Periods Joint Savings InverseMass ResidueBounds

theorem high_broad (l : n+1 < 12079) (h : ∀ i ≤ n, 3145728 ≤ orbit shortcut i x) :
    Broad n x := by
  have p : 0 < x := lt_of_lt_of_le (by decide : 0 < 3145728) (h 0 (by omega))
  by_contra w
  obtain ⟨i,t,u,e⟩ := (obstruction p).mp w
  obtain ⟨_,d,v,a⟩ := overshoot (shortcut_positive p i) e
  have b := packed_error (t:=t) (shortcut_positive p i) (fun j r => by
    rw [← shortcut_orbit_add]; exact h _ (by omega))
  linarith only [a,b,farey (by omega : t < 12079) v]

theorem forced_visit (p : 0 < x) (l : n+1 < 12079) (h : ¬Broad n x) :
    ∃ t ≤ n+9169, orbit shortcut t x = 1 := by
  have u : ¬∀ i ≤ n, 3145728 ≤ orbit shortcut i x := fun a => h (high_broad l a)
  push Not at u
  obtain ⟨i,v,e⟩ := u
  obtain ⟨j,r,g⟩ := range_hit (shortcut_positive p i) e
  exact ⟨i+j,by omega,by rw [shortcut_orbit_add]; exact g⟩

theorem cycle_length (p : 0 < x) (m : ¬ReachesOne step x) (k0 : 0 < k)
    (w : orbit shortcut k x = x) : 12079 ≤ k := by
  have a := positive_loop p k0 w
  rw [drift_eq p,error_gap,w] at a
  have g : 0 < LogTwoThree.diff k (oddSteps k x) := by
    rw [LogTwoThree.diff]
    unfold gap at a
    linarith only [a]
  have b := packed_error (t:=k) p (fun _ _ => misses p m)
  rw [error_gap,w,gap] at b
  by_contra! l
  have c := farey l g
  rw [LogTwoThree.diff] at c
  linarith only [b,c]

theorem same_parities (h : x ≡ y [MOD 2^k]) (l : i < k) :
    orbit shortcut i x % 2 = orbit shortcut i y % 2 := by
  have f (j : ℕ) (v : j ≤ k) : oddSteps j x = oddSteps j y := by
    have q : x % 2^j = y % 2^j := h.of_dvd (Nat.pow_dvd_pow _ v)
    rw [← (shortcut_digit_split j x).1,q,(shortcut_digit_split j y).1]
  have e := f (i+1) l
  rw [oddSteps_add,oddSteps_add,f i l.le] at e
  simp only [oddSteps] at e
  split at e <;> split at e <;> omega

open Census

/-- A putative counterexample shares each short observation word and
arbitrarily many initial parities with starts of every sufficiently large
finite first-arrival time. The parity condition also holds for neighbours. -/
theorem compatible (p : 0 < x) (h : ¬ReachesOne step x) (l : n+1 < 12079) (k L : ℕ) :
    ∃ C : ℕ, ∀ m D : ℕ, C+9*m ≤ D →
      ∃ t d : ℕ, t+d = D ∧ ∃ S : Finset ℕ, 2^m ≤ S.card ∧ Apart L S ∧
        ∀ y ∈ S, y ≡ x [MOD 2^k] ∧ ∀ i ≤ L,
          Same n x (y+i) ∧ Clock (y+i) t d ∧
          ∀ j < k, orbit shortcut j (y+i) % 2 = orbit shortcut j (x+i) % 2 := by
  have v := high_broad (x:=x) l (fun _ _ => misses p h)
  obtain ⟨C,f⟩ := word_clocks v (by positivity : 0 < 2^k) x L
  refine ⟨C,fun m D g => ?_⟩
  obtain ⟨t,d,e,S,c,a,u⟩ := f m D g
  refine ⟨t,d,e,S,c,a,fun y hy => ⟨(u y hy).1,fun i hi => ?_⟩⟩
  obtain ⟨b,q⟩ := (u y hy).2 i hi
  exact ⟨b,q,fun j v => same_parities ((u y hy).1.add_right i) v⟩

end
end ConjectureLab.Collatz.LeadTrit
