module

public import ConjectureLab.CollatzPalindromeTree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Checking all positions of a minimum up to a certified cap
-/

@[expose] public section
namespace ConjectureLab.Collatz.Palindrome

open Filter Finset LeadTrit Real LogTwoThree

noncomputable section

variable {x y t d s i j k m n q : ℕ}

abbrev Claim := ℕ → ℕ → ℕ → Bool

def checkAll (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && checkAll f n

theorem all_true {f : ℕ → Bool} (w : checkAll f n = true) (a : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [checkAll,Bool.and_eq_true] at w
    by_cases v : i = n
    · exact v.symm ▸ w.1
    exact ih w.2 (by omega)

def row (q : ℕ) (ok : Claim) (m : ℕ) :=
  checkAll (fun i => follow q m (ok i m) (q-i) i m || absent q m i m) q

def check (q : ℕ) (ok : Claim) (n : ℕ) :=
  checkAll (fun j => row q ok (j+1)) n

theorem sound {ok : Claim} (e : check q ok n = true)
    (c : q*2^q ≤ 3*(n+1)*(2^q-3^rank q))
    (p : 0 < x) (h : Minimal q x) (b : Bottom q x i m) :
    ok i m (orbit shortcut q x) = true := by
  have l : m ≤ n := by
    by_contra! a
    have w := c.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 a))
    rw [Nat.mul_sub] at w
    have d : 0 < q*2^q := Nat.mul_pos h.record.1 (by positivity)
    have := h.cap p b
    omega
  have z := b.pos p
  unfold check at e
  have w := all_true e (show m-1 < n by omega)
  change row q ok (m-1+1) = true at w
  rw [Nat.sub_add_cancel z,row] at w
  have r := all_true w b.index
  change (follow q m (ok i m) (q-i) i m || absent q m i m) = true at r
  rwa [h.follow b _ (Nat.add_sub_of_le b.index.le) b.value,
    h.not_absent p b b.index b.value,Bool.or_false] at r

end
end ConjectureLab.Collatz.Palindrome
