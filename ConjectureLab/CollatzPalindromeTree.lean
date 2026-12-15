module

public import ConjectureLab.CollatzPalindromePrefix
public import ConjectureLab.CollatzFluxParents
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ruling out a candidate minimum by its prefix or suffix
-/

@[expose] public section
namespace ConjectureLab.Collatz.Palindrome

open Filter Finset LeadTrit Real LogTwoThree

noncomputable section

variable {x y t d s i j k m n q : ℕ}

/-- Prune the reverse tree only when a necessary inequality fails. -/
def absent (q m : ℕ) : ℕ → ℕ → Bool
  | 0, y => !possible q m 0 y
  | i+1, y =>
    if possible q m (i+1) y then
      absent q m i (2*y) && (if y%3=2 then absent q m i (2*(y/3)+1) else true)
    else true

theorem Minimal.not_absent (h : Minimal q x) (p : 0 < x) (b : Bottom q x k m)
    (a : i < q) (w : orbit shortcut i x = y) : absent q m i y = false := by
  induction i generalizing y with
  | zero => simp only [absent,h.possible p b a w,Bool.not_true]
  | succ i ih =>
    rw [absent,ite_eq_left (h.possible p b a w)]
    rw [shortcut_orbit_add] at w
    rcases Flux.parents w with e|⟨u,e⟩
    · rw [ih (by omega) e,Bool.false_and]
    rw [ite_eq_left u,ih (by omega) e,Bool.and_false]

/-- Test the required assertion at the exit, discarding impossible suffixes. -/
def follow (q m : ℕ) (ok : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, y => ok y
  | t+1, j, y =>
    if m ≤ y ∧ bit y = digit q j then follow q m ok t (j+1) (shortcut y)
    else true

theorem Minimal.follow (h : Minimal q x) (b : Bottom q x k m) (ok : ℕ → Bool)
    (a : i+t = q) (w : orbit shortcut i x = y) :
    Palindrome.follow q m ok t i y = ok (orbit shortcut q x) := by
  induction t generalizing i y with
  | zero =>
    rw [Nat.add_zero] at a
    rw [Palindrome.follow,← w,a]
  | succ t ih =>
    have u : i < q := by omega
    subst y
    rw [Palindrome.follow,ite_eq_left (And.intro (b.least i u) (h.digit u))]
    exact ih (by omega) (by rw [shortcut_orbit_add]; rfl)

end
end ConjectureLab.Collatz.Palindrome
