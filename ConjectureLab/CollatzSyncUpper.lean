module

public import ConjectureLab.CollatzSyncScales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A logarithmic dependence on the block size without an additive error term
-/

@[expose] public section
namespace ConjectureLab.Collatz.Synchronization

open Finset Partners Real
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H : ℕ}

variable {D : ℕ} {f : ℕ → ℝ}

def blockConstant := 801*rowConstant

theorem block_pos : 1 ≤ blockConstant := by unfold blockConstant; linarith [row_pos]

theorem small_time (g : 2*H^2 ≤ t) (a : 0 < n) (q : t < 100*n+H^2) :
    (H:ℝ) ≤ blockConstant*n := by
  have h := small_scale g (by omega) a
  have u : 0 ≤ rowConstant*n := mul_nonneg (by linarith [row_pos]) (by positivity)
  unfold blockConstant
  linarith only [u,h]

theorem conditional (g : 2*H^2 ≤ t) (h : OnBits b f) (p : ∀ x, 0 ≤ f x)
    (v : ∀ x, f x ≤ 2^b) (e : avg t f = 1) (a : 0 < n) (u : 2*b ≤ n)
    (d : 2^b*(D+1) ≤ 2^n) : (H:ℝ)*remain t D f ≤ blockConstant*n := by
  rcases le_or_gt (100*n+H^2) t with r|r
  · have l := rare_mass g h p v a (by omega) (by omega) d t (by omega)
    have w : 0 ≤ remain t D (part f n D) :=
      (avg t).nonneg fun x => mul_nonneg (part_nonneg p _ _ x) (mark_nonneg _)
    have j : (H:ℝ)*remain t D (part f n D) ≤ 800*rowConstant :=
      (le_mul_of_one_le_left (mul_nonneg (by positivity) w) (by exact_mod_cast a)).trans l
    have z := (Nat.le_mul_of_pos_left (D+1) (Nat.two_pow_pos b)).trans d
    have k := loss_bound a z u h p r
    rw [e,mul_one] at k
    have c := le_mul_of_one_le_right (by linarith [row_pos] : 0 ≤ rowConstant)
      (by exact_mod_cast a : (1:ℝ) ≤ n)
    rw [separate t D p n,mul_add,blockConstant]
    linarith only [c,k,j]
  have c := remain_le p t D
  rw [e] at c
  exact (mul_le_of_le_one_right (by positivity) c).trans (small_time g a r)

theorem block_upper (g : 2*H^2 ≤ t) (a : 0 < n) (z : D+1 ≤ 2^n) :
    (H:ℝ)*tail D t ≤ blockConstant*n := by
  have e := conditional (b := 0) g (f := fun _ => 1) (fun _ _ _ => rfl)
    (fun _ => by norm_num) (fun _ => by norm_num) (avg_const t 1) a
    (by omega) (D := D) (by simpa using z)
  unfold remain at e
  simpa only [one_mul,tail] using e

end
end ConjectureLab.Collatz.Synchronization
