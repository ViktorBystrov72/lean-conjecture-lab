module

public import ConjectureLab.CollatzAffineFusion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The total cost of decreasing unequal odd counts

At gap g the first e binary digits of 3^g and 1 agree. The
next digit differs. The sum of e+1 over g=1,...,G is at most
7G/2. This gives a linear bound even though e is unbounded.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Fusion
open Finset

noncomputable section

open Partners Savings

variable {g n e : ℕ}

def bits (g : ℕ) : ℕ := g.factorization 2

theorem bits_odd (n : ℕ) : bits (2*n+1) = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by omega)

theorem bits_even (p : 0 < n) : bits (2*n) = 1+bits n := by
  unfold bits
  rw [Nat.factorization_mul (by decide) p.ne',Finsupp.add_apply,Nat.prime_two.factorization_self]

def delay (g : ℕ) := if g%2=0 then 2+bits g else 1

theorem delay_odd (n : ℕ) : delay (2*n+1) = 1 := by
  rw [delay,ite_eq_right (by omega)]

theorem delay_even (p : 0 < n) : delay (2*n) = 3+bits n := by
  rw [delay,ite_eq_left (by omega),bits_even p]
  omega

private theorem odd_form (n : ℕ) : ∃ t : ℕ, 3^(2*n+1)=3+8*t := by
  induction n with
  | zero => exact ⟨0,rfl⟩
  | succ n ih =>
    obtain ⟨t,h⟩ := ih
    exact ⟨3+9*t,by rw [show 2*(n+1)+1=2*n+1+2 by omega,pow_add,h]; ring⟩

/-- Exact order of divisibility, including the first squaring. -/
theorem order_two (p : 0 < g) :
    ∃ u : ℕ, ¬2 ∣ u ∧ 3^g=1+2^delay g*u := by
  induction g using Nat.strong_induction_on with
  | ind g ih =>
    by_cases even : g%2=0
    · obtain ⟨n,rfl⟩ : ∃ n, g=2*n := ⟨g/2,by omega⟩
      rw [delay_even (by omega),mul_comm 2 n,pow_mul]
      by_cases a : n%2=0
      · obtain ⟨m,rfl⟩ : ∃ m, n=2*m := ⟨n/2,by omega⟩
        obtain ⟨u,h,b⟩ := ih (2*m) (by omega) (by omega)
        rw [delay,ite_eq_left a] at b
        refine ⟨u+2*(2^bits (2*m)*u^2),by omega,?_⟩
        rw [b,pow_add,pow_add]
        ring
      · obtain ⟨m,rfl⟩ : ∃ m, n=2*m+1 := ⟨n/2,by omega⟩
        obtain ⟨t,h⟩ := odd_form m
        refine ⟨1+2*(3*t+4*t^2),by omega,?_⟩
        rw [h,bits_odd]
        ring
    · obtain ⟨n,rfl⟩ : ∃ n, g=2*n+1 := ⟨g/2,by omega⟩
      obtain ⟨t,h⟩ := odd_form n
      exact ⟨1+4*t,by omega,by rw [h,delay_odd]; ring⟩

theorem mismatch (p : 0 < g) : ¬3^g ≡ 1 [MOD 2^(delay g+1)] := by
  obtain ⟨u,h,a⟩ := order_two p
  rw [a,pow_succ]
  intro b
  have d := Nat.ModEq.add_left_cancel (Nat.ModEq.refl 1)
    (show 1+2^delay g*u ≡ 1+0 [MOD 2^delay g*2] from b)
  exact h ((Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos _)).mp
    (Nat.modEq_zero_iff_dvd.mp d))

def bitSum : ℕ → ℕ
  | 0 => 0
  | n+1 => bitSum n + bits (n+1)

theorem bitSum_even (n : ℕ) : bitSum (2*n) = n+bitSum n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := bits_even (show 0 < n+1 by omega)
    rw [show 2*(n+1)=2*n+1+1 by omega] at h ⊢
    rw [bitSum,h,bitSum,bits_odd,ih,show bitSum (n+1) = bitSum n + bits (n+1) from rfl]
    omega

theorem bitSum_le (n : ℕ) : bitSum n ≤ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | p
    · exact le_rfl
    have a := ih (n/2) (by omega)
    have b := bitSum_even (n/2)
    rcases (show n=2*(n/2) ∨ n=2*(n/2)+1 by omega) with h | h
    · exact (congrArg bitSum h).le.trans (by omega)
    · apply (congrArg bitSum h).le.trans
      rw [bitSum,bits_odd]
      omega

def cost : ℕ → ℕ
  | 0 => 0
  | n+1 => cost n + (delay (n+1)+1)

theorem cost_even (n : ℕ) : cost (2*n) = 6*n+bitSum n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := delay_even (show 0 < n+1 by omega)
    rw [show 2*(n+1)=2*n+1+1 by omega] at h ⊢
    rw [cost,h,cost,delay_odd,ih,bitSum]
    omega

theorem cost_le (g : ℕ) : 2*cost g ≤ 7*g := by
  have b := cost_even (g/2)
  have h := bitSum_le (g/2)
  rcases (show g=2*(g/2) ∨ g=2*(g/2)+1 by omega) with l | l
  · have := congrArg cost l
    omega
  · have v := congrArg cost l
    rw [cost,delay_odd] at v
    omega

end
end Fusion
end ConjectureLab.Collatz
