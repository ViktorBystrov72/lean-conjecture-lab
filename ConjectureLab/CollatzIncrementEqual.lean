module

public import ConjectureLab.CollatzIncrementSixteen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equal corrections force the same time and a tripled source
-/

@[expose] public section
namespace ConjectureLab.Collatz.Increments

open Finset Filter Partners Frontier Savings Spectrum DyadicMin
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

theorem equal_sources (a : Optimal (d+1) t x z) (b : Optimal d s y z) :
    diff d z = 0 ↔ t=s ∧ y=3*x := by
  rw [diff,correction_eq a,correction_eq b,score,score,pow_succ]
  constructor
  · intro e
    have h : (3:ℝ)^d * (2^t*y) = 3^d * (2^s*(3*x)) := by
      field_simp at e
      linarith only [e]
    have f := mul_left_cancel₀ (by positivity : (3:ℝ)^d ≠ 0) h
    exact odd_pow_unique b.odd (by have := a.odd; omega : ¬2 ∣ 3*x) (by exact_mod_cast f)
  rintro ⟨rfl,rfl⟩
  push_cast
  ring

theorem extend_equal (a : Optimal (d+1) t x z) (l : 0 < d) (e : diff d z = 0) :
    Optimal d t (3*x) z := by
  have u : ¬3 ∣ z := by
    rw [← a.path.1]
    exact unit_target (by rw [a.path.2]; omega)
  obtain ⟨y,b⟩ := opt_at l u
  obtain ⟨rfl,rfl⟩ := (equal_sources a b).mp e
  exact b

theorem first_change (u : ¬3 ∣ z) : 0 < diff 0 z := by
  have h := initial_credit u (by decide : 0 < 1)
  rw [diff,show correction 0 z = 0 from rfl,sub_zero]
  exact lt_of_lt_of_le (by norm_num) h

theorem second_change (u : ¬3 ∣ z) : diff 1 z ≠ 0 := by
  intro e
  obtain ⟨x,a⟩ := opt_at (by decide : 0 < 2) u
  have b := extend_equal a (by decide) e
  have h := (image_of_path a.path).trans (image_of_path b.path).symm
  have p := a.odd
  have r := increases (show 0 < x by omega) 1
  rw [h] at r
  change 3*grow x < grow (3*x) at r
  rw [grow_odd (by omega : x%2=1),grow_odd (by omega : (3*x)%2=1)] at r
  omega

end
end ConjectureLab.Collatz.Increments
