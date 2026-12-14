module

public import ConjectureLab.CollatzQueryWave
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Weighted counts and changes of target

Moving the target by 3^d times q moves every start by 2^k times q.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Census

open Finset Partners

variable {d k x y n v w : ℕ}

def tally (f : ℕ → ℤ) (k d y : ℕ) := ∑ x ∈ fibre k d y, f x

theorem tally_step (f : ℕ → ℤ) (k d y : ℕ) :
    tally f (k+1) (d+1) y = tally f k (d+1) (2*y) +
      if y%3=2 then tally f k d (parent y) else 0 := by
  by_cases a : y%3=2
  · have e : fibre (k+1) (d+1) y = fibre k (d+1) (2*y) ∪ fibre k d (parent y) := by
      ext x
      simp only [last_step,a,true_and,mem_union]
    have h : Disjoint (fibre k (d+1) (2*y)) (fibre k d (parent y)) := by
      refine disjoint_left.mpr fun x l r => ?_
      have := (mem.mp l).2
      have := (mem.mp r).2
      omega
    rw [ite_eq_left a,tally,e,sum_union h]
    rfl
  have e : fibre (k+1) (d+1) y = fibre k (d+1) (2*y) := by
    ext x
    simp only [last_step,a,false_and,or_false]
  rw [ite_eq_right a,add_zero,tally,e]
  rfl

theorem tally_no_odds (f : ℕ → ℤ) (k y : ℕ) : tally f k 0 y = f (2^k*y) := by
  have e : fibre k 0 y = {2^k*y} := by
    ext x
    rw [mem,mem_singleton]
    exact ⟨fun h => Frontier.image_of_path h,fun h => h.symm ▸ halves k y⟩
  rw [tally,e,sum_singleton]

theorem tally_empty (f : ℕ → ℤ) (e : size k d y = 0) : tally f k d y = 0 := by
  rw [tally,card_eq_zero.mp e,sum_empty]

theorem translate (k d q y : ℕ) :
    fibre k d (3^d*q+y) = (fibre k d y).image fun x => 2^k*q+x := by
  rw [reduced,reduced k d y,Nat.mul_add_mod,Nat.mul_add_div (by positivity),image_image]
  simp only [Function.comp_def,mul_add,add_assoc]

theorem tally_shift (f : ℕ → ℤ) (k d q y : ℕ) :
    tally f k d (3^d*q+y) = ∑ x ∈ fibre k d y, f (2^k*q+x) := by
  rw [tally,translate,sum_image]
  exact fun _ _ _ _ h => Nat.add_left_cancel h

theorem tally_three (u : ¬3 ∣ v) (z : w%3 = (2*v)%3) (n a k d y : ℕ) :
    tally (wave n a) k d y + tally (wave n a) k d (3^(n+d)*v+y) +
      tally (wave n a) k d (3^(n+d)*w+y) = 0 := by
  have l : ¬3 ∣ 2^k*v := Frontier.scale_unit u k
  have h : (2^k*w)%3 = (2*(2^k*v))%3 := by
    rw [mul_left_comm 2 (2^k) v]
    exact (show w ≡ 2*v [MOD 3] from z).mul_left _
  rw [Nat.add_comm n d,pow_add,mul_assoc,mul_assoc (3^d),tally_shift,tally_shift,tally,
    ← sum_add_distrib,← sum_add_distrib]
  apply sum_eq_zero
  intro x _
  rw [mul_left_comm (2^k) (3^n),mul_left_comm (2^k) (3^n)]
  exact wave_zero l h _ _ _

end ConjectureLab.Collatz.Census
