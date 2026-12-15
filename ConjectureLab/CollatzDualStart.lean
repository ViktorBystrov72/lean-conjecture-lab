module

public import ConjectureLab.CollatzDualWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two initial readings obtained by exact division
-/

@[expose] public section
namespace ConjectureLab.Collatz.BinaryReadings

open Filter Finset LeadTrit Partners Real Periods
open Palindrome (rank residue ones ones_step ones_add ones_sum)

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c : ℕ}

def reading (x d : ℕ) := Nat.log 2 (16 * orbit grow (d-2) x / 3^(2-d))

theorem start_zero (x : ℕ) : reading x 0 = Nat.log 2 (16*x/9) := rfl

theorem start_one (x : ℕ) : reading x 1 = Nat.log 2 (16*x/3) := rfl

theorem shifted (p : 0 < x) (d : ℕ) : reading x (d+2) = position x d+4 := by
  rw [reading,Nat.add_sub_cancel,Nat.sub_eq_zero_of_le (by omega : 2 ≤ d+2),
    pow_zero,Nat.div_one,position]
  have e (n b : ℕ) (a : 0 < n) : Nat.log 2 (2^b*n) = Nat.log 2 n+b := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [pow_succ',mul_assoc,mul_comm 2,Nat.log_mul_base (by decide)
        (by positivity),ih,add_assoc]
  exact e _ 4 (grows p d)

theorem height (p : 0 < x) : 2 ≤ Nat.log 3 (16*x) :=
  (Nat.le_log_iff_pow_le (by decide) (by positivity)).mpr (by norm_num; omega)

theorem reading_iff (p : 0 < x) (d t : ℕ) :
    reading x d = t ↔ OneAt (16*x) (Nat.log 3 (16*x)-2+d) t := by
  have l := height p
  rcases le_total d 2 with a|a
  · rw [initial (by positivity) (by omega),reading,Nat.sub_eq_zero_of_le a,
      show Nat.log 3 (16*x)-(Nat.log 3 (16*x)-2+d)=2-d by omega]
    rfl
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le a
  rw [add_comm 2 b,show Nat.log 3 (16*x)-2+(b+2)=Nat.log 3 (16*x)+b by omega,
    restored (by positivity),position,show 16=2^4 by rfl,grow_scale]
  rw [reading,Nat.add_sub_cancel,Nat.sub_eq_zero_of_le (by omega : 2 ≤ b+2),pow_zero,
    Nat.div_one]
  rfl

/-- Consecutive readings, including the two initial divisions. -/
theorem reading_stride (p : 0 < x) (d : ℕ) :
    reading x (d+1) = reading x d+1 ∨ reading x (d+1) = reading x d+2 := by
  let t := reading x d
  obtain ⟨a,b⟩ := (reading_iff p d t).mp rfl
  have h := ones_step t (16*x)
  rw [b] at h
  rcases bit_cases (orbit shortcut (t+1) (16*x)) with e|e
  · exact Or.inl ((reading_iff p _ (t+1)).mpr ⟨by omega,e⟩)
  have l := ones_step (t+1) (16*x)
  rw [e] at l
  right
  apply (reading_iff p _ (t+1+1)).mpr
  refine ⟨by omega,?_⟩
  rw [shortcut_orbit_add (t+1) 1]
  exact no_adjacent (shortcut_positive (by positivity) _) e

end
end ConjectureLab.Collatz.BinaryReadings
