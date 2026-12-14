module

public import ConjectureLab.CollatzInverseCover
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith

/-!
# Inverse clock with uniform additive error

Compose the short paths from the ternary cover. Each block consumes at
least two shortcuts per odd input after padding. This bounds the ratio
for the error inherited from earlier blocks by 3/4.
-/


@[expose] public section
namespace ConjectureLab.Collatz
namespace Partners
open Finset

namespace Cover

def clock (d : ℕ) := 5*d/2+3

private theorem unit {z : ℕ} (u : ¬3 ∣ z) (i : ℕ) : ¬3 ∣ 2^i*z := by
  intro h
  rcases Nat.prime_three.dvd_mul.mp h with a | b
  · have := Nat.prime_three.dvd_of_dvd_pow a
    omega
  · exact u b

private theorem pad {e j z v : ℕ} (u : ¬3 ∣ z) (p : Path e j z v)
    (loss : 2*(2^e*v) ≤ 2*(3^j*z)+2^e) {a : ℕ} (le : e ≤ a) :
    ∃ w, ¬3 ∣ w ∧ Path a j w v ∧ 2*(2^a*v) ≤ 2*(3^j*w)+2^a := by
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le le
  rw [hi,Nat.add_comm]
  refine ⟨2^i*z,unit u i,p.pad _,?_⟩
  rw [pow_add]
  linarith only [Nat.mul_le_mul_left (2^i) loss]

private theorem ratio {j a : ℕ} (pos : 0 < j) (le : 2*j ≤ a) :
    4*3^j ≤ 3*2^a := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  apply Nat.le_trans _ (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide) le))
  rw [pow_mul,pow_succ,pow_succ]
  have := Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) i
  rw [show 2^2 = 4 by decide] at *
  omega

/-- From any ternary unit, exactly d odd steps can be realized within
the indicated clock. The normalized affine offset is at most two. -/
theorem invert (d : ℕ) {v : ℕ} (u : ¬3 ∣ v) :
    ∃ y, ¬3 ∣ y ∧ Path (clock d) d y v ∧
      2^clock d*v ≤ 3^d*y + 2*2^clock d := by
  induction d using Nat.strong_induction_on generalizing v with
  | ind d ih =>
    rcases Nat.eq_zero_or_pos d with rfl | pos
    · exact ⟨_,unit u _,halves (clock 0) v,by rw [pow_zero,one_mul]; omega⟩
    obtain ⟨j,e,z,hj,le,upper,more,uz,p,loss⟩ := short pos u
    rcases le.eq_or_lt with eq | lt
    · subst j
      obtain ⟨y,uy,q,err⟩ := pad uz p loss (show e ≤ clock d from upper)
      exact ⟨y,uy,q,by omega⟩
    let a := clock d - clock (d-j)
    have time : clock d = clock (d-j) + a := by unfold a clock; omega
    have floor : 5*j/2 ≤ a := by unfold a clock; omega
    obtain ⟨w,uw,q,err⟩ := pad uz p loss ((more lt).trans floor)
    obtain ⟨y,uy,h,hy⟩ := ih (d-j) (by omega) uw
    refine ⟨y,uy,?_,?_⟩
    · have path := h.join q
      rwa [← time,Nat.sub_add_cancel le] at path
    · have ratio' := ratio hj (by omega : 2*j ≤ a)
      have A := Nat.mul_le_mul_left (2^clock (d-j)) err
      have B := Nat.mul_le_mul_left (3^j) hy
      have C := Nat.mul_le_mul_left (2^clock (d-j)) ratio'
      rw [time,pow_add,show 3^d = 3^(d-j)*3^j by
          rw [← pow_add,Nat.sub_add_cancel le]]
      linarith only [A,B,C]

/-- Extra initial divisions can be specified without increasing the
normalized error. -/
theorem invert_at {d t v : ℕ} (u : ¬3 ∣ v) (le : clock d ≤ t) :
    ∃ y, ¬3 ∣ y ∧ Path t d y v ∧ 2^t*v ≤ 3^d*y + 2*2^t := by
  obtain ⟨y,uy,p,err⟩ := invert d u
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le le
  rw [hi,Nat.add_comm]
  refine ⟨2^i*y,unit uy i,p.pad _,?_⟩
  rw [pow_add]
  linarith only [Nat.mul_le_mul_left (2^i) err]

end Cover

end Partners
end ConjectureLab.Collatz
