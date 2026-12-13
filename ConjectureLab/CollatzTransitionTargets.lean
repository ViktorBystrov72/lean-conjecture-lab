module

public import ConjectureLab.CollatzTransitionSection
public import ConjectureLab.CollatzProgressionExamples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Ternary heads in each arithmetic progression leading to a fixed target

At an arbitrary positive ternary head and any positive target
prime to three, all starting residues can be realized with the
same suffix length, time and odd count. Use a common inverse
time to a suitably chosen doubling of the target.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Transitions
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers Separation Tally

variable {v z M t : ℕ}

theorem choose_power (p : 0 < v) (big : 2^t*v ≤ z) :
    ∃ k l : ℕ, 3^l*z ≤ 2^t*(2^k*v) ∧ 2^t*(2^k*v)<3^l*(z+1) := by
  obtain ⟨N,f⟩ := smooth_prefix z (lt_of_lt_of_le (by positivity) big)
  have g : N ≤ 2^N*v := Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ p)
  obtain ⟨i,l,w⟩ := f (2^N*v) g
  have left := (Nat.le_div_iff_mul_le (by positivity)).mp w.ge
  have right := (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_of_le w.le)
  have le : i+t ≤ N := by
    apply Nat.le_of_not_gt
    intro lt
    have small := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide : 1 < 2) lt) p
    rw [pow_add] at small
    have h := Nat.mul_le_mul_right (2^i) big
    have j := Nat.le_mul_of_pos_right (z*2^i) (by positivity : 0 < (3:ℕ)^l)
    nlinarith only [left,h,j,small]
  obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le le
  refine ⟨k,l,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos i)
    rw [eq,pow_add,pow_add] at left
    nlinarith only [left]
  · apply Nat.lt_of_mul_lt_mul_left (a := 2^i)
    rw [eq,pow_add,pow_add] at right
    nlinarith only [right]

theorem from_power {t d k l L n : ℕ} (p : Path t d n (2^k*v)) (need : t ≤ L)
    (lo : 3^l*(3^L*(3*z+1)) ≤ 2^t*(2^k*v))
    (hi : 2^t*(2^k*v) < 3^l*(3^L*(3*z+1)+1)) :
    3^(L+l+1)*z ≤ 3^d*n ∧ 3^d*n < 3^(L+l+1)*(z+1) := by
  have en := shortcut_envelope t n
  rw [p.1,p.2] at en
  have h := Nat.pow_le_pow_right (by decide : 0 < 3) (show t ≤ L+l by omega)
  rw [pow_add] at h
  rw [pow_succ,pow_add]
  have s := Nat.le_mul_of_pos_right (3^l) (show 0 < (3:ℕ)^L by positivity)
  constructor
  · nlinarith only [lo,en.2,h,Nat.zero_le (2^t)]
  · nlinarith only [hi,en.1,s,Nat.zero_le (3^l)]

/-- One suffix size, shortcut time and odd count for all starting residues. -/
theorem target_head (pz : 0 < z) (pm : 0 < M) (u : ¬3 ∣ v) (R : ℕ) :
    ∃ a t d, R ≤ a ∧ ∀ c, ∃ n, R < n ∧ n / 3^a = z ∧ n ≡ c [MOD M] ∧ Path t d n v := by
  obtain ⟨d,t,_,_,_,route⟩ := Progressions.schedule pm
  have pv : 0 < v := Nat.pos_of_ne_zero (fun e => u (e ▸ dvd_zero 3))
  let L := t+d+R+2^t*v
  have big : 2^t*v ≤ 3^L*(3*z+1) := by
    apply le_trans _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    exact (show 2^t*v ≤ L by unfold L; omega).trans
      (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide) _))
  obtain ⟨k,l,lo,hi⟩ := choose_power pv big
  let a := L+l+1-d
  have add : L+l+1=d+a := by unfold a L; omega
  refine ⟨a,t+k,d,by unfold a L; omega,fun c => ?_⟩
  obtain ⟨n,p,h⟩ := route (2^k*v) (scale_unit u k) c
  have e := from_power p (by unfold L; omega) lo hi
  rw [add,pow_add,mul_assoc,mul_assoc] at e
  have x := Nat.le_of_mul_le_mul_left e.1 (by positivity)
  have y := Nat.lt_of_mul_lt_mul_left e.2
  rw [mul_comm (3^a)] at x y
  have large : R < n := by
    have h1 : R < 3^a := Nat.lt_two_pow_self.trans_le
      ((Nat.pow_le_pow_left (by decide : 2 ≤ 3) R).trans
        (Nat.pow_le_pow_right (by decide) (by unfold a L; omega)))
    exact h1.trans_le ((Nat.le_mul_of_pos_left _ pz).trans x)
  refine ⟨n,large,le_antisymm (Nat.le_of_lt_succ
    ((Nat.div_lt_iff_lt_mul (by positivity)).mpr y))
      ((Nat.le_div_iff_mul_le (by positivity)).mpr x),h,?_⟩
  exact p.join (halves k v)

end
end Transitions
end ConjectureLab.Collatz
