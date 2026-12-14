module

public import ConjectureLab.CollatzMinimumRecurrence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# What happens at a change of minimizing image

The old source either remains optimal or loses to an image with
fewer factors of two. In the latter case the odd part increases
by a factor strictly greater than six.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Minima

noncomputable section

open Finset Filter Partners Savings OddMass InverseMass Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

theorem next_image (d : ℕ) : grow (bottom d) = 2^time d * (3*target d+1) := by
  have := target_odd d
  rw [bottom_eq d]
  change orbit grow 1 _ = _
  rw [grow_scale]
  exact congrArg (2^time d * ·) (grow_odd (by omega))

theorem between (d : ℕ) :
    2^time d * (3*target d) < 2^time (d+1) * target (d+1) ∧
    2^time (d+1) * target (d+1) ≤ 2^time d * (3*target d+1) := by
  rw [← bottom_eq (d+1),← next_image,mul_left_comm,← bottom_eq d]
  exact ⟨bottom_next d,bottom_grow d⟩

theorem follows (h : time d ≤ time (d+1)) :
    2^(time (d+1)-time d) * target (d+1) = 3*target d+1 := by
  obtain ⟨a,b⟩ := between d
  have e : 2^time (d+1) = 2^time d*2^(time (d+1)-time d) := by
    rw [← pow_add,Nat.add_sub_of_le h]
  rw [e,mul_assoc] at a b
  have t := Nat.two_pow_pos (time d)
  exact Nat.le_antisymm (Nat.le_of_mul_le_mul_left b t) (Nat.lt_of_mul_lt_mul_left a)

theorem continues_iff (d : ℕ) : bottom (d+1) = grow (bottom d) ↔ time d ≤ time (d+1) := by
  rw [next_image]
  constructor
  · intro e
    obtain ⟨_,_,b⟩ := attained (d+1)
    exact (target_read b).div_iff.mp (by rw [b,e]; exact dvd_mul_right _ _)
  intro h
  rw [bottom_eq (d+1),← follows h,← mul_assoc,← pow_add,Nat.add_sub_of_le h]

theorem jumped (h : time (d+1) < time d) :
    let r := time d - time (d+1)
    2^r*(3*target d) < target (d+1) ∧ target (d+1) < 2^r*(3*target d+1) := by
  obtain ⟨a,b⟩ := between d
  have e : 2^time d = 2^time (d+1)*2^(time d-time (d+1)) := by
    rw [← pow_add,Nat.add_sub_of_le h.le]
  have lt : 2^time (d+1)*target (d+1) < 2^time d*(3*target d+1) := by
    apply lt_of_le_of_ne b
    rw [← bottom_eq (d+1),← next_image]
    exact mt (continues_iff d).mp h.not_ge
  rw [e,mul_assoc] at a lt
  exact ⟨Nat.lt_of_mul_lt_mul_left a,Nat.lt_of_mul_lt_mul_left lt⟩

theorem jump_size (h : bottom (d+1) ≠ grow (bottom d)) :
    6*target d < target (d+1) := by
  have t := lt_of_not_ge (mt (continues_iff d).mpr h)
  apply lt_of_le_of_lt _ (jumped t).1
  rw [show 6*target d = 2^1*(3*target d) by ring]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

theorem normal_path (h : bottom (d+1) = grow (bottom d)) :
    Path (time (d+1)-time d) 1 (target d) (target (d+1)) := by
  refine Frontier.path_to_odd (target_pos d) ?_ (target_odd _)
  change grow _ = _
  have := target_odd d
  rw [grow_odd (by omega),follows ((continues_iff d).mp h)]

end
end Minima
end ConjectureLab.Collatz
