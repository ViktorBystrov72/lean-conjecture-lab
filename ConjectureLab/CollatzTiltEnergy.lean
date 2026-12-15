module

public import ConjectureLab.CollatzTiltCharges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The displacement estimate survives the change in digit probabilities
-/

@[expose] public section
namespace ConjectureLab.Collatz.Tilt

open Finset Partners Real Synchronization
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W : ℕ}

def flux (P : Duo) := energy P.see

theorem flux_nonneg (P : Duo) : 0 ≤ flux P := energy_nonneg _

variable (θ : Bias) (P : Duo)

theorem flux_step : 99*advance θ flux P ≤ 98*flux P + 101*rent P := by
  have e := mix_le θ P.ref (flux_nonneg (P.next 0)) (flux_nonneg (P.next 1))
  have g : 0 ≤ (flux (P.next 0)+flux (P.next 1))/2 :=
    div_nonneg (add_nonneg (flux_nonneg _) (flux_nonneg _)) (by norm_num)
  have b := e.trans (mul_le_mul_of_nonneg_right (add_le_add_right θ.small 1) g)
  unfold flux at b
  conv at b => rhs; rw [energy_sym.next, energy_sym.next]
  have q := energy_move P.see
  unfold move at q
  have w : 0 ≤ cost P.see := mul_nonneg (weight_pos _).le (live_nonneg _)
  unfold advance flux rent
  linarith only [b,q,w,energy_nonneg P.see]

theorem flux_sum (h : flux P ≤ 1) (t : ℕ) :
    visitSum θ t P flux ≤ 50000000000*(visitSum θ t P returns+1) := by
  have e := (visitSum θ t P).mono (fun Q => flux_step θ Q)
  simp only [Mass.scale,Mass.plus] at e
  linarith only [e,h,rent_sum θ P t,telescope θ P flux t,(mean θ t P).nonneg flux_nonneg,
    (visitSum θ t P).nonneg returns_nonneg]

theorem high_flux (z : P.see.gap=0)
    (d : ¬(P.see.x ≤ P.see.y+2^74 ∧ P.see.y ≤ P.see.x+2^74)) :
    100000000000 ≤ flux P := by
  have a : (2:ℝ)^74 ≤ |(P.see.y:ℝ)-P.see.x| := by
    rw [le_abs]
    rcases (by omega : P.see.x + 2^74 ≤ P.see.y ∨ P.see.y + 2^74 ≤ P.see.x) with h|h
    · left
      have : (P.see.x:ℝ) + 2^74 ≤ P.see.y := by exact_mod_cast h
      linarith
    right
    have : (P.see.y:ℝ) + 2^74 ≤ P.see.x := by exact_mod_cast h
    linarith
  rw [flux,energy,amplitude,offset,diff,z,weight_one,pow_zero,div_one,one_mul]
  exact le_sqrt_of_sq_le ((by norm_num : (100000000000:ℝ)^2 ≤ 2^74).trans a)

theorem return_split :
    100000000000*returns P ≤ 100000000000*near (2^74) P.see + flux P := by
  unfold returns home near
  by_cases e : P.see.gap=0 ∧ P.see.x ≠ P.see.y
  · rw [yes e]
    by_cases l : P.see.x ≤ P.see.y+2^74 ∧ P.see.y ≤ P.see.x+2^74
    · rw [yes ⟨e.1,e.2,l⟩]
      exact le_add_of_nonneg_right (flux_nonneg _)
    exact (show 100000000000*1 ≤ flux P by simpa only [mul_one] using high_flux P e.1 l).trans
      (le_add_of_nonneg_left (mul_nonneg (by norm_num) (mark_nonneg _)))
  rw [no e,mul_zero]
  exact add_nonneg (mul_nonneg (by norm_num) (mark_nonneg _)) (flux_nonneg _)

theorem uniform_returns (h : flux P ≤ 1) (t : ℕ) :
    visitSum θ t P returns ≤ 2^460 := by
  have l := (visitSum θ t P).mono return_split
  rw [Mass.scale,Mass.plus,Mass.scale] at l
  have q := close_time θ P (by decide : 2^74 < 2^75) t
  rw [show 460=230+230 from rfl,pow_add]
  norm_num at q l ⊢
  linarith only [l,q,flux_sum θ P h t]

end
end ConjectureLab.Collatz.Tilt
