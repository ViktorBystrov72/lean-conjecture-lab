module

public import ConjectureLab.CollatzHalfCount

/-!
# At least six exponent mismatches on a half-turn

The comparison is on the exponents between successive odd inputs.
A full lap has 137,528,045,312 such exponents. Both endpoints of
each comparison are read inside the same finite word.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns

open Finset

variable {Y T : ℕ → ℕ} {n F x s : ℕ}

namespace Half

/-- Positions of unequal exponents at cyclic distance n in a word of length 2n. -/
def mismatches (E : ℕ → ℕ) (n : ℕ) : Finset ℕ :=
  (range (n+n)).filter fun i => E i ≠ E ((i+n)%(n+n))

theorem Circuit.mod_digit (c : Circuit Y T n F) {i : ℕ} (hi : i < n+n) :
    digit T ((i+n)%(n+n)) = digit T (i+n) := by
  by_cases l : i < n
  · rw [Nat.mod_eq_of_lt (by omega : i+n < n+n)]
  rw [Nat.mod_eq_sub_mod (by omega : n+n ≤ i+n),Nat.mod_eq_of_lt (by omega : i+n-(n+n) < n+n)]
  have a := c.digit_period (i+n-(n+n))
  rw [show i+n-(n+n)+n+n = i+n by omega] at a
  exact a.symm

theorem Circuit.six_mod (c : Circuit Y T n F) : 6 ≤ (mismatches (digit T) n).card := by
  have e : mismatches (digit T) n = changes T n 0 (n+n) := by
    unfold mismatches changes
    apply filter_congr
    intro j l
    rw [Nat.zero_add,c.mod_digit (mem_range.mp l)]
  rw [e]
  exact c.six 0

end Half

/-- Every odd rotation of the return has at least six half-turn mismatches. -/
theorem High.half_turn (h : High (2^71) x 355504839929)
    (e : orbit step 355504839929 x = x) (r : Run Y T) (init : Y 0 = orbit step s x) :
    6 ≤ (Half.mismatches (Half.digit T) 68764022656).card := by
  have high (i : ℕ) : 2^71 ≤ orbit step i (Y 0) := by
    rw [init,← travel]
    obtain ⟨j,l,a⟩ := lap_reduce (by decide) e (s+i)
    exact a ▸ h j l.le
  have loop : orbit step 355504839929 (Y 0) = Y 0 := by
    rw [init,← travel,Nat.add_comm s,travel,e]
  exact (Half.circuit_of_return r high loop rfl rfl).six_mod

/-- The initial value need not be odd. Choose an odd input on the lap
and list its successive odd inputs together with their division clock. -/
theorem High.exists_half_turn (h : High (2^71) x 355504839929)
    (e : orbit step 355504839929 x = x) :
    ∃ s < 355504839929, ∃ Y T : ℕ → ℕ, Run Y T ∧ Y 0 = orbit step s x ∧
      6 ≤ (Half.mismatches (Half.digit T) 68764022656).card := by
  obtain ⟨s,l,o,_⟩ := odd_minimum (by decide) (fun i u =>
    (by decide : 1 ≤ 2^71).trans (h i u)) e
  obtain ⟨Y,T,r,v⟩ := run_exists o
  exact ⟨s,l,Y,T,r,v,h.half_turn e r v⟩

end ConjectureLab.Collatz.Returns
