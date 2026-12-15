module

public import ConjectureLab.CollatzSyncAnchor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Growth of the displacement from the unrounded comparison point
-/

@[expose] public section
namespace ConjectureLab.Collatz.Synchronization

open Finset Partners Real
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H : ℕ}

def close (s x i : ℕ) : Prop :=
  orbit shortcut s (x+i) ≤ cell s (oddSteps s (x+i)) x + 128

def buffer (s x i : ℕ) : ℝ :=
  2^s*((orbit shortcut s (x+i):ℝ)+1)-3^oddSteps s (x+i)*x

theorem buffer_lower (s x i : ℕ) : (2:ℝ)^s ≤ buffer s x i := by
  have l : (3:ℝ)^oddSteps s (x+i)*x ≤ 2^s * (orbit shortcut s (x+i):ℝ) := by
    exact_mod_cast (Nat.mul_le_mul_left _ (Nat.le_add_right x i)).trans
      (shortcut_envelope s (x+i)).1
  unfold buffer
  linarith only [l]

theorem distant_buffer (h : ¬close s x i) : 128*(2:ℝ)^s ≤ buffer s x i := by
  let k := oddSteps s (x+i)
  have g : 3^k*x ≤ (cell s k x+1)*2^s := by
    rw [add_mul,one_mul]
    exact (Nat.lt_div_mul_add (Nat.two_pow_pos _)).le
  have b : cell s k x+1+128 ≤ orbit shortcut s (x+i) := by
    change ¬orbit shortcut s (x+i) ≤ cell s k x + 128 at h
    omega
  have r := Nat.mul_le_mul_right (2^s) b
  have l : 3^k*x + 128*2^s ≤ orbit shortcut s (x+i)*2^s := by
    exact (Nat.add_le_add_right g _).trans (by rw [← add_mul]; exact r)
  have c : (3:ℝ)^k*x + 128*2^s ≤ orbit shortcut s (x+i)*(2:ℝ)^s := by exact_mod_cast l
  change 128*(2:ℝ)^s ≤ 2^s*((orbit shortcut s (x+i):ℝ)+1)-3^k*x
  linarith only [c,show 0 ≤ (2:ℝ)^s by positivity]

theorem next_odd (s y : ℕ) :
    oddSteps (s+1) y = oddSteps s y + tick (orbit shortcut s y) := by
  rw [oddSteps_add]
  have g := congrArg Prod.fst (one_label (orbit shortcut s y) 0)
  simpa only [label,zero_add] using congrArg (oddSteps s y + ·) g

theorem buffer_step (s x i : ℕ) :
    buffer (s+1) x i ≤ 3^tick (orbit shortcut s (x+i))*buffer s x i + 2^s := by
  let y := orbit shortcut s (x+i)
  have e : 2*((shortcut y:ℝ)+1) ≤ 3^tick y*((y:ℝ)+1)+1 := by
    have a : (tick y:ℝ)+1 ≤ 3^tick y := by
      rcases (by unfold tick; omega : tick y = 0 ∨ tick y = 1) with h|h <;>
        rw [h] <;> norm_num
    linarith only [a,step_cast y]
  rw [buffer,buffer,next_odd,pow_succ,pow_add,shortcut_orbit_add s 1]
  change 2^s*2*((shortcut y:ℝ)+1)-_ ≤ 3^tick y*(2^s*((y:ℝ)+1)-_)+2^s
  linarith only [mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ (2:ℝ)^s)]

end
end ConjectureLab.Collatz.Synchronization
