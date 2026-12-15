module

public import ConjectureLab.CollatzPalindromeCone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# At most q candidate minima per position and ternary scale
-/

@[expose] public section
namespace ConjectureLab.Collatz.Palindrome

open Filter Finset LeadTrit Real LogTwoThree

noncomputable section

variable {x y t d s i j k m n q : ℕ}

theorem center_le (p : 0 < m) (i : ℕ) : center i m ≤ 3*m*2^i :=
  Nat.mul_le_mul (Nat.mul_le_mul_left _ (place_bounds p).1)
    (Nat.pow_log_le_self 3 (by positivity))

theorem Minimal.window (h : Minimal q x) (p : 0 < x) (b : Bottom q x i m) :
    3*m*2^i < 3*center i m+i*2^i ∧ center i m < (m+(q-i))*2^i := by
  have u := b.pos p
  obtain ⟨v,w⟩ := h.cone p b.index b.value u b.least
  have r := Nat.mul_le_mul_left (q-i) (center_le u i)
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a:=m)
    linarith only [v]
  apply Nat.lt_of_mul_lt_mul_left (a:=3*m)
  linarith only [w,r]

def base (i e : ℕ) := 3*3^e*3^rank i/2^i

theorem Minimal.slot (h : Minimal q x) (p : 0 < x) (b : Bottom q x i m) :
    base i (Nat.log 3 m)+i < m+q ∧ m ≤ base i (Nat.log 3 m)+i := by
  obtain ⟨v,w⟩ := h.window p b
  have a := b.index
  change center i m/2^i+i < m+q ∧ m ≤ center i m/2^i+i
  have l := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^i)).mpr w
  refine ⟨by omega,?_⟩
  have t := Nat.lt_div_mul_add (a:=center i m) (by positivity : 0 < 2^i)
  by_contra! r
  have g := Nat.mul_le_mul_right (2^i) r
  rw [Nat.succ_eq_add_one] at g
  linarith only [g,t,v,show 0 ≤ i*2^i from Nat.zero_le _]

/-- The offset runs from 0 through q-1. Some slots may have no realization. -/
def candidate (i e s : ℕ) := base i e + i - s

def scales (q : ℕ) := Nat.log 3 (16*q^16)+1

theorem Minimal.locate (h : Minimal q x) (p : 0 < x) (b : Bottom q x i m) :
    Nat.log 3 m < scales q ∧ ∃ s < q, candidate i (Nat.log 3 m) s = m := by
  have w := (h.polynomial p b).1
  have v : m ≤ 16*q^16 := by omega
  obtain ⟨l,r⟩ := h.slot p b
  refine ⟨Nat.lt_succ_of_le (Nat.log_mono_right v),base i (Nat.log 3 m)+i-m,by omega,?_⟩
  unfold candidate
  omega

end
end ConjectureLab.Collatz.Palindrome
