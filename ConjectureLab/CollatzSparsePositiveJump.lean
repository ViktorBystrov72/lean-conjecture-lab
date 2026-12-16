module

public import ConjectureLab.CollatzPrefixWord
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arithmetic jumps by a maximal pair of runs

A transition uses two trailing-zero counts, shifts and one power
of three computed by successive squaring. The power used for a
trailing-zero count is recovered from the xor with the predecessor.
This module has no diophantine hypothesis.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive

section

variable {x y a b k t d n : ℕ}

/-- Number of trailing zeros on a positive input. -/
def trailing (x : ℕ) := ((x ^^^ (x-1))+1).log2 - 1

def oddPart (x : ℕ) := x >>> trailing x

theorem xor_pred (o : y%2 = 1) (a : ℕ) :
    (2^a*y ^^^ (2^a*y - 1)) + 1 = 2^(a+1) := by
  have one (z : ℕ) (p : 0 < z) : (z ^^^ (z-1))%2=1 :=
    Nat.xor_mod_two_eq_one.mpr (by omega)
  induction a with
  | zero =>
    rw [pow_zero,one_mul,pow_one]
    have h := Nat.xor_div_two (a:=y) (b:=y-1)
    rw [show (y-1)/2=y/2 by omega,Nat.xor_self] at h
    have := one y (by omega)
    omega
  | succ a ih =>
    have pos : 0 < 2^a*y := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
    rw [pow_succ' 2 a,mul_assoc,pow_succ 2 (a+1)]
    have h := Nat.xor_div_two (a:=2*(2^a*y)) (b:=2*(2^a*y)-1)
    rw [show 2*(2^a*y)/2 = 2^a*y by omega,
      show (2*(2^a*y)-1)/2 = 2^a*y-1 by omega] at h
    have := one (2*(2^a*y)) (by omega)
    omega

theorem split_eq (eq : x=2^a*y) (o : y%2 = 1) :
    trailing x=a ∧ oddPart x=y := by
  have v : trailing x=a := by
    rw [trailing,eq,xor_pred o,Nat.log2_eq_log_two,Nat.log_pow (by decide),Nat.add_sub_cancel]
  refine ⟨v,?_⟩
  rw [oddPart,v,Nat.shiftRight_eq_div_pow,eq,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]

theorem split_spec (px : 0 < x) :
    x=2^trailing x*oddPart x ∧ oddPart x%2=1 := by
  obtain ⟨a,y,odd,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd px.ne' 2 (by decide)
  have h : y%2=1 := by omega
  obtain ⟨f,g⟩ := split_eq eq h
  rw [f,g]
  exact ⟨eq,h⟩

/-- Exponentiation by squaring with a single recursive call. -/
def powerThree (a : ℕ) : ℕ :=
  if a = 0 then 1
  else
    let q := powerThree (a/2)
    if a%2=0 then q*q else 3*(q*q)
termination_by a
decreasing_by omega

theorem powerThree_eq (a : ℕ) : powerThree a = 3^a := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    rw [powerThree]
    by_cases z : a=0
    · simp [z]
    rw [ite_eq_right z,ih (a/2) (by omega)]
    split
    · rw [← pow_add,show a/2+a/2=a by omega]
    change 3*(3^(a/2)*3^(a/2))=3^a
    rw [← pow_add,← pow_succ',show a/2+a/2+1=a by omega]

structure Jump where
  ones : ℕ
  zeros : ℕ
  next : ℕ

def jump (x : ℕ) : Jump :=
  let a := trailing (x+1)
  let z := powerThree a * ((x+1) >>> a) - 1
  let b := trailing z
  ⟨a,b,z >>> b⟩

theorem jump_of_block (e : PrefixRuns.Block x a b y) (o : y%2=1) :
    jump x = ⟨a,b,y⟩ := by
  obtain ⟨q,first,last⟩ := e.share
  have odd : q%2=1 := by
    by_contra! z
    have r : 2 ∣ 3^a*q := dvd_mul_of_dvd_right (by omega : 2 ∣ q) _
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero e.zeros.ne'
    rw [pow_succ',mul_assoc] at last
    omega
  obtain ⟨a₁,a₂⟩ := split_eq first odd
  have h : 3^a*q-1=2^b*y := by omega
  obtain ⟨b₁,b₂⟩ := split_eq h o
  change Jump.mk (trailing (x+1)) (trailing (powerThree (trailing (x+1))*oddPart (x+1)-1))
    (oddPart (powerThree (trailing (x+1))*oddPart (x+1)-1)) = _
  rw [a₁,a₂,powerThree_eq,b₁,b₂]

theorem jump_spec (o : x%2=1) (live : x ≠ 1) :
    PrefixRuns.Block x (jump x).ones (jump x).zeros (jump x).next ∧
      (jump x).next%2=1 := by
  obtain ⟨a,b,y,e,p⟩ := PrefixRuns.next_block (by omega : 1 < x) o
  rw [jump_of_block e p]
  exact ⟨e,p⟩

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive
