module

public import ConjectureLab.CollatzResidueWindow
public import ConjectureLab.CollatzDelayExamples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Recovering a first visit and certifying the outcome of the update
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace ResidueBounds

noncomputable section

open Finset Filter Partners Savings InverseMass Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

open Delays

theorem initial_bounds (c : Clock x t d) (n : ℕ) :
    guesses x n ≤ d ∧ slot x (guesses x n) ≤ t := by
  have a := guesses_le (clock_fixed c).le n
  exact ⟨a,((slot_strict c.pos).monotone a).trans_eq (slot_time c)⟩

theorem stop_time (p : 0 < x) (w : update x (guesses x n) = guesses x n)
    (h : orbit shortcut (slot x (guesses x n)) x = 1) :
    Arrival x (slot x (guesses x n)+guesses x n) :=
  ((stop_hit p w).mp ((reachesOne_iff_shortcut x).mpr ⟨_,h⟩)).first.2

theorem by_counts : CollatzConjecture ↔ ∀ x : ℕ, 0 < x → ∃ n,
    update x (guesses x n) = guesses x n ∧ orbit shortcut (slot x (guesses x n)) x = 1 := by
  constructor
  · intro f x p
    obtain ⟨t,d,c⟩ := exists_clock p (f x p)
    refine ⟨d,?_⟩
    rw [recover_count c le_rfl,slot_time c]
    exact ⟨clock_fixed c,c.path.1⟩
  intro h x p
  obtain ⟨n,w,e⟩ := h x p
  exact ⟨_,(stop_time p w e).1⟩

theorem counterexample_iff (p : 0 < x) :
    ¬ReachesOne step x ↔
      (∀ j, j < update x j) ∨ (∃ n, update x (guesses x n) = guesses x n ∧
        orbit shortcut (slot x (guesses x n)) x ≠ 1) := by
  constructor
  · intro h
    by_cases m : ∀ j, j < update x j
    · exact .inl m
    push Not at m
    obtain ⟨j,w⟩ := m
    exact .inr ⟨j,fixed_after w,fun e => h ((reachesOne_iff_shortcut x).mpr ⟨_,e⟩)⟩
  rintro (a|⟨n,w,g⟩) h
  · obtain ⟨t,d,c⟩ := exists_clock p h
    exact (a d).ne (clock_fixed c).symm
  exact g ((stop_hit p w).mp h).path.1

theorem integer_time (c : Clock x t d) : Nat.clog 2 (x*6^d) = t+d := by
  have l : x*6^d = x*3^d * 2^d := by
    rw [show (6:ℕ)=3*2 by decide,mul_pow,mul_assoc]
  obtain ⟨a,b⟩ := integer_window c
  have h := (Nat.clog_le_iff_le_pow (by decide : 1 < 2) (x:=x*6^d) (y:=t+d)).mpr
    (by rw [l,pow_add]; exact Nat.mul_le_mul_right _ a)
  apply le_antisymm h
  by_contra! u
  have g := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show Nat.clog 2 (x*6^d)+1 ≤ t+d from u)
  have v := Nat.le_pow_clog (by decide : 1 < 2) (x*6^d)
  rw [pow_succ',pow_add] at g
  have z := (Nat.mul_le_mul_left 2 v).trans g
  rw [l,← mul_assoc] at z
  exact (Nat.mul_lt_mul_of_pos_right b (by positivity : 0 < 2^d)).not_ge z

theorem sample_steps :
    update 27 0 = 4 ∧ update 27 4 = 9 ∧ update 27 9 = 15 ∧
    update 27 15 = 21 ∧ update 27 21 = 29 ∧ update 27 29 = 35 ∧
    update 27 35 = 39 ∧ update 27 39 = 41 ∧ update 27 41 = 41 := by decide +kernel

theorem sample_total : Nat.clog 2 (1723519*6^207) = 556 := integer_time long_example

end
end ResidueBounds
end ConjectureLab.Collatz
