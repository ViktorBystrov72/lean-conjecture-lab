module

public import ConjectureLab.CollatzLinearSyncConstants
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The shifted squares vanish initially
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearSync

open Finset Partners Real Synchronization Tilt
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W D J M : ℕ}

variable {S : Finset Row} {R : Row} {ξ : ℝ}

theorem room (h : Small n J m) (a : 1 ≤ J) (b : J ≤ n) :
    50000*n+steps n+duration J*m+duration J ≤ horizon n := by
  have l := (h.bounds a).2.1
  unfold steps half horizon
  unfold duration at *
  omega

theorem initial_zero (b : Below S (50000*n)) (a : Top S R)
    (h : Small n (width n) S.card) (l : width n ≤ n) :
    energy (horizon n) (bar (width n) n 0 S) R S = 0 := by
  apply sum_eq_zero
  intro P p
  have g : (Duo.mk P R).see.gap ≤ 50000*n := by
    have := b R a.1
    have := b P (mem_of_mem_erase p)
    rw [gap_value]
    simp only
    omega
  have u := score_bound (limits n) (g.trans (by unfold horizon; omega : 50000*n ≤ horizon n))
  have v : ((Duo.mk P R).see.gap:ℝ) ≤ 50000*n := by exact_mod_cast g
  have w : (allowance (width n):ℝ)*S.card ≤ n := by
    exact_mod_cast (h.bounds (wide n).1).2.2.1
  have e : score (horizon n) ⟨P,R⟩ + bar (width n) n 0 S ≤ 0 := by
    rw [bar,half]
    push_cast
    linarith only [v,w,u,(Nat.cast_le.mpr l : (width n:ℝ) ≤ n),Nat.cast_nonneg (α := ℝ) n]
  rw [term,square,max_eq_right e]
  norm_num

theorem small_bill (p : 1024 ≤ n) (h : Small n J m) (a : 1 ≤ J) :
    102*(m:ℝ)+(steps n:ℝ)*m*bill J < (n:ℝ)^2 := by
  have u : 10^25*(bill J:ℝ)*m ≤ n := by exact_mod_cast (h.bounds a).2.2.2
  have v : (m:ℝ) ≤ n := by exact_mod_cast (h.bounds a).1
  have e : (1024:ℝ) ≤ n := by exact_mod_cast p
  have r : (0:ℝ) < n := by linarith
  unfold steps half
  push_cast
  linarith only [v,r,mul_le_mul_of_nonneg_left e r.le,mul_le_mul_of_nonneg_left u r.le]

end
end ConjectureLab.Collatz.LinearSync
