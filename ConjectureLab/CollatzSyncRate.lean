module

public import ConjectureLab.CollatzSyncUpper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A two-sided bound at every block size and time
-/

@[expose] public section
namespace ConjectureLab.Collatz.Synchronization

open Finset Partners Real
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H : ℕ}

variable {D : ℕ}

theorem constant_size : 2*blockConstant+2 ≤ (2:ℝ)^198 := by
  norm_num [blockConstant,rowConstant,pairConstant,reserve]

theorem root_bound (t : ℕ) :
    2*(Nat.sqrt (t/2))^2 ≤ t ∧ √((t:ℝ)+1) ≤ 2*((Nat.sqrt (t/2):ℝ)+1) := by
  have a := Nat.sqrt_le (t/2)
  have b := Nat.lt_succ_sqrt (t/2)
  rw [Nat.succ_eq_add_one] at b
  refine ⟨by rw [sq]; omega,sqrt_le_iff.mpr ⟨by positivity,?_⟩⟩
  have g : (t:ℝ)+1 ≤ 2*((Nat.sqrt (t/2):ℝ)+1)*((Nat.sqrt (t/2):ℝ)+1) := by
    rw [mul_assoc]
    exact_mod_cast (show t+1 ≤ 2*((Nat.sqrt (t/2)+1)*(Nat.sqrt (t/2)+1)) by omega)
  nlinarith

theorem rate {v : ℝ} (a : 0 < n) (l : v ≤ 1)
    (h : ∀ H : ℕ, 2*H^2 ≤ t → (H:ℝ)*v ≤ blockConstant*n) (p : 0 ≤ v) :
    √((t:ℝ)+1)*v ≤ 2^198*n := by
  have b : 1 ≤ (n:ℝ) := by exact_mod_cast a
  have e := mul_le_mul_of_nonneg_right constant_size (Nat.cast_nonneg (α := ℝ) n)
  have g := root_bound t
  linarith only [l,b,h _ g.1,mul_le_mul_of_nonneg_right g.2 p,e]

theorem failure_bits (D t : ℕ) : OnBits t (failure t D) := by
  intro x y e
  have h : Fusion.Run t x D ↔ Fusion.Run t y D :=
    ⟨fun g => g.congr e.symm, fun g => g.congr e⟩
  rw [failure,failure,h]

theorem tail_anti (D : ℕ) : Antitone (tail D) := by
  intro s t h
  rw [tail,tail,← (failure_bits D s).avg_eq h]
  exact (avg t).mono fun _ => mark_mono fun b g => b (g.next h)

theorem sharp_order (a : 0 < k) (l : 2^k ≤ D+1) (u : D+1 ≤ 2^n) (t : ℕ) :
    (k:ℝ) ≤ √((k:ℝ)^2+3*((t-k:ℕ):ℝ))*tail D t ∧
      √((t:ℝ)+1)*tail D t ≤ 2^198*n := by
  have p : 0 < n := lt_of_not_ge fun e => by
    rw [Nat.eq_zero_of_le_zero e,pow_zero] at u
    have := Nat.lt_two_pow_self (n := k)
    omega
  refine ⟨(block_lower a l (t-k)).trans (mul_le_mul_of_nonneg_left
    (tail_anti D (by omega)) (by positivity)),?_⟩
  have v : tail D t ≤ 1 := ((avg t).mono (f := failure t D) (g := fun _ => 1)
    (fun _ => mark_le _)).trans_eq (avg_const _ _)
  exact rate p v (fun _ e => block_upper e p u) ((avg t).nonneg (fun _ => mark_nonneg _))

end
end ConjectureLab.Collatz.Synchronization
