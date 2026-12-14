module

public import ConjectureLab.CollatzDefectPrecision
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Multiplicative constants at a fixed exponential base

A bound at the critical base itself is equivalent to bounded excess
of the worst inverse time above its limiting slope. No boundedness
assumption at that endpoint enters the proof of the common rate.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Frontier
open Finset

noncomputable section

open Partners

variable {ρ C : ℝ} {d t n : ℕ}

/-- One more ternary digit suffices to include the unit condition on
the start. The high digits of a lift then contribute a multiple of three. -/
theorem supply_iff_finite :
    Supply d t ↔ ∀ x < 3^(d+1), ¬3 ∣ x →
      ∃ y < 3*2^t, ¬3 ∣ y ∧ orbit shortcut t y = x ∧ oddSteps t y = d := by
  constructor
  · intro h x low ux
    obtain ⟨y,uy,p⟩ := h x ux
    obtain ⟨_,_,e⟩ := shortcut_digit_split t y
    rw [p.1,p.2] at e
    rw [pow_succ,mul_comm] at low
    have l : y/2^t < 3 := by rw [e,Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))]; exact low
    exact ⟨y,(Nat.div_lt_iff_lt_mul (Nat.two_pow_pos t)).mp l,uy,p⟩
  · intro h x ux
    let a := x%3^(d+1)
    let b := x/3^(d+1)
    have eq : 3^(d+1)*b + a = x := Nat.div_add_mod x _
    have unit : ¬3 ∣ a := by
      rw [pow_succ',mul_assoc] at eq
      omega
    obtain ⟨y,_,uy,o,c⟩ := h a (Nat.mod_lt _ (Nat.pow_pos (by decide))) unit
    refine ⟨2^t*(3*b)+y,?_,?_,?_⟩
    · rw [mul_left_comm]
      omega
    · rw [orbit_shortcut_affine,c,o,← mul_assoc,← pow_succ,eq]
    · rw [oddSteps_affine,c]

def ClockRate (ρ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, (2:ℝ)^worst d ≤ C*ρ^d

theorem Rate.clock (r : Rate ρ) : ClockRate ρ := by
  obtain ⟨C,p,h⟩ := r
  refine ⟨max 1 (2*C),by positivity,fun d => ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have a := (worst_bounds 0).2
    rw [show worst 0 = 0 by omega,pow_zero,pow_zero,mul_one]
    exact le_max_left _ _
  obtain ⟨i,_,l⟩ := worst_witness (by decide : 0 < 1) hd 0
  have c := h d (2^(0+i)*1) (by positivity)
  have a : (2:ℝ)^worst d ≤ 2*(defect d (2^(0+i)*1):ℝ) := by exact_mod_cast l
  have nonneg : 0 ≤ ρ^d := nonneg_of_mul_nonneg_right
    ((Nat.cast_nonneg _).trans c) p
  exact (a.trans (by linarith only [c] : (2:ℝ)*(defect d (2^(0+i)*1):ℝ) ≤
    2*C*ρ^d)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) nonneg)

theorem ClockRate.rate (r : ClockRate ρ) (hr : 3 < ρ) : Rate ρ := by
  obtain ⟨C,p,h⟩ := r
  let B := C*ρ/(ρ-3)
  have rp : 0 < ρ := by linarith
  have bp : 0 < B := div_pos (by positivity) (by linarith)
  have room : B*ρ = 3*B + C*ρ := by
    have a : B*(ρ-3) = C*ρ := div_mul_cancel₀ _ (by linarith)
    linarith only [a]
  refine ⟨B,bp,?_⟩
  intro d n pn
  induction d generalizing n with
  | zero =>
    have e := finite_upper pn 0
    rw [range_zero,sum_empty] at e
    rw [show defect 0 n = 0 by omega,Nat.cast_zero,pow_zero,mul_one]
    exact bp.le
  | succ d ih =>
    obtain ⟨y,py,a⟩ := recurrence pn d
    have le : 2*(defect (d+1) n:ℝ) ≤ 6*defect d y + (2:ℝ)^worst (d+1) :=
      by exact_mod_cast a
    have b := h (d+1)
    rw [pow_succ] at b ⊢
    linarith only [le,ih y py,b,congrArg (fun x => x*ρ^d) room,
      pow_pos (by norm_num : (0:ℝ)<2) (worst (d+1))]

theorem endpoint_iff : Rate critical ↔ ClockRate critical :=
  ⟨Rate.clock,fun h => h.rate critical_gt_three⟩

end
end Frontier
end ConjectureLab.Collatz
