module

public import ConjectureLab.CollatzSyncPrefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simultaneous synchronization on a cylinder within a quadratic number of steps
-/

@[expose] public section
namespace ConjectureLab.Collatz.Synchronization

open Finset Partners Real
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H : ℕ}

open Fusion (Run)
variable {D : ℕ}

def deadline (n : ℕ) : ℕ := (2^198*n)^2

theorem time_ge (n : ℕ) : n ≤ deadline n := by
  have e : n ≤ 2^198*n := Nat.le_mul_of_pos_left _ (by positivity)
  exact e.trans (Nat.le_self_pow (by decide) _)

theorem some_block {f : ℕ → ℝ} (t : ℕ) (h : avg t f < 1) : ∃ z < 2^t, f z < 1 := by
  by_contra! q
  have e : (∑ _ ∈ range (2^t), (1:ℝ)) ≤ ∑ z ∈ range (2^t), f z :=
    sum_le_sum fun z b => q z (mem_range.mp b)
  have g : avg t (fun _ => 1) ≤ avg t f :=
    div_le_div_of_nonneg_right e (by positivity)
  rw [avg_const] at g
  exact h.not_ge g

theorem short_run (l : r < 2^b) (p : 0 < n) (u : 2*b ≤ n) (d : 2^b*(D+1) ≤ 2^n) :
    ∃ x < 2^deadline n, x%2^b = r ∧ Run (deadline n) x D := by
  let t := deadline n
  have g : b ≤ t := le_trans (by omega : b ≤ n) (time_ge n)
  have z : (2:ℝ)^198*n < √((t:ℝ)+1) := by
    apply (lt_sqrt (by positivity)).mpr
    unfold t deadline
    push_cast
    linarith
  have v := (prefix_rate l g p u d).trans_lt z
  have h : avg (t-b) (fun y => failure t D (2^b*y+r)) < 1 := by
    exact lt_of_mul_lt_mul_left (by rw [mul_one]; exact v) (by positivity : 0 ≤ √((t:ℝ)+1))
  obtain ⟨y,a,e⟩ := some_block _ h
  refine ⟨2^b*y+r,?_,by rw [Nat.mul_add_mod,Nat.mod_eq_of_lt l],?_⟩
  · have c := Nat.mul_le_mul_left (2^b) (show y+1 ≤ 2^(t-b) from a)
    rw [mul_add,mul_one,← pow_add,Nat.add_sub_of_le g] at c
    exact (Nat.add_lt_add_left l _).trans_le c
  by_contra k
  have : failure t D (2^b*y+r) = 1 := yes k
  exact e.ne this

end
end ConjectureLab.Collatz.Synchronization
