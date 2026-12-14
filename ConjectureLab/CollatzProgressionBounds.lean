module

public import ConjectureLab.CollatzProgressionBinary
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Uniform bounds using only the full modulus

Let J be the ceiling of the base-three logarithm of M. Every
positive modulus M allows a common odd count at most 2J+6
and a common time at most (370669+16J)M. The factor 3^(4h)
used to handle a binary prefix is absorbed by its modulus.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Progressions
open Finset

noncomputable section

open Positions Frontier Partners Savings

variable {M m d t v a j s r h : ℕ}

def depth (M : ℕ) := 2*Nat.clog 3 M + 6
def allowance (M : ℕ) := (370669+16*Nat.clog 3 M)*M

theorem four_blocks (a r : ℕ) :
    3^(4*((a+r)/7+1)) ≤ 81*(2^r*3^a) := by
  let b := (a+r)/7
  have q := Nat.pow_le_pow_left (by decide : 3^4 ≤ 2^7) b
  rw [← pow_mul,← pow_mul] at q
  have l := q.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_div_le (a+r) 7))
  rw [add_comm a r,pow_add] at l
  rw [mul_add,mul_one,pow_add,mul_comm _ (3^4)]
  exact Nat.mul_le_mul_left (3^4)
    (l.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) a)))

theorem binary_cost (pm : 0<m) (e : M=2^r*(m*3^a)) :
    5*r+length m ((a+r)/7+1) (Nat.clog 3 m) ≤ allowance M := by
  have l : m*3^(4*((a+r)/7+1)) ≤ 81*M := by
    apply (Nat.mul_le_mul_left m (four_blocks a r)).trans
    rw [e]
    exact le_of_eq (by ring)
  have x := Nat.le_mul_of_pos_left (m*3^a) (Nat.two_pow_pos r)
  have h : m ≤ M := (Nat.le_mul_of_pos_right m (by positivity : 0 < (3:ℕ)^a)).trans
    (x.trans_eq e.symm)
  have p : r ≤ M := (Nat.lt_two_pow_self (n := r)).le.trans
    ((Nat.le_mul_of_pos_right (2^r) (show 0 < m*3^a by positivity)).trans_eq e.symm)
  have g := Nat.mul_le_mul h (Nat.clog_mono_right 3 h)
  unfold length allowance
  linarith only [l,p,h,g]

theorem binary_depth (pm : 0<m) (e : M=2^r*(m*3^a)) :
    r+(2*Nat.clog 3 m+5) ≤ depth M := by
  let J := Nat.clog 3 M
  have h : 3^(r/2)*m ≤ 3^J := by
    apply le_trans _ (Nat.le_pow_clog (by decide : 1 < 3) M)
    have x := Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) (r/2)
    rw [← pow_mul] at x
    rw [e]
    exact Nat.mul_le_mul (x.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_div_le _ _)))
      (Nat.le_mul_of_pos_right _ (by positivity))
  have q : r/2 ≤ J := by
    apply Nat.le_of_not_lt
    intro u
    exact (Nat.pow_lt_pow_right (by decide : 1<3) u).not_ge
      ((Nat.le_mul_of_pos_right (3^(r/2)) pm).trans h)
  have k : Nat.clog 3 m ≤ J-r/2 := by
    apply Nat.clog_le_of_le_pow
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3:ℕ)^(r/2))
    rw [← pow_add,Nat.add_sub_of_le q]
    exact h
  unfold depth
  unfold J at *
  omega

theorem schedule (p : 0<M) :
    ∃ d t, 0<d ∧ d ≤ depth M ∧ t ≤ allowance M ∧ Routes M d t := by
  obtain ⟨r,n,odd,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd p.ne' 2 (by decide)
  have np : n ≠ 0 := by omega
  obtain ⟨a,m,u,f⟩ := Nat.exists_eq_pow_mul_and_not_dvd np 3 (by decide)
  rw [mul_comm] at f
  have om : ¬2 ∣ m := fun h => odd (f.symm ▸ dvd_mul_of_dvd_left h _)
  have pm : 0<m := by omega
  rw [f] at eq
  have g := general (r := r) (a := a) om u (Nat.le_pow_clog (by decide : 1 < 3) m)
    (by omega : 0 < (a+r)/7+1) (by omega)
  rw [← eq] at g
  exact ⟨_,_,by omega,binary_depth pm eq,binary_cost pm eq,g⟩

end
end Progressions
end ConjectureLab.Collatz
