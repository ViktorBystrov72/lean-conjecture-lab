module

public import ConjectureLab.CollatzTiltHorizon
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An interval of counts and a common real origin for the affine rows
-/

@[expose] public section
namespace ConjectureLab.Collatz.Tilt

open Finset Partners Real Synchronization
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W : ℕ}

def residual (ξ : ℝ) (P : Row) : ℝ := P.2 - (3:ℝ)^P.1 * ξ
def centre (ξ : ℝ) (t z : ℕ) : ℝ := (ξ+z)/2^t

structure Inside (a W : ℕ) (ξ : ℝ) (P : Row) : Prop where
  lo : a ≤ P.1
  hi : P.1 ≤ a+W
  start : 0 ≤ residual ξ P
  stop : residual ξ P ≤ 2^W

def Fits (W : ℕ) (S : Finset Row) : Prop :=
  ∃ a ξ, 0 ≤ ξ ∧ ∀ P ∈ S, Inside a W ξ P

def reference (a W : ℕ) (ξ : ℝ) : Row :=
  (a+300*W,⌈(3:ℝ)^(a+300*W)*ξ⌉₊)

theorem reference_est {ξ : ℝ} (p : 0 ≤ ξ) (a W : ℕ) :
    0 ≤ residual ξ (reference a W ξ) ∧ residual ξ (reference a W ξ) ≤ 1 := by
  simp only [residual,reference]
  exact ⟨sub_nonneg.mpr (Nat.le_ceil _),by
    linarith only [Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ 3^(a+300*W)*ξ)]⟩

variable {ξ : ℝ} {P : Row}

theorem Inside.gap (h : Inside a W ξ P) :
    P.1 ≤ (reference a W ξ).1 ∧
    299*W ≤ (Duo.mk P (reference a W ξ)).see.gap ∧
    (Duo.mk P (reference a W ξ)).see.gap ≤ 300*W := by
  simp only [gap_value,reference]
  have := h.lo
  have := h.hi
  omega

theorem weight_decay (b : 299*W ≤ j) : weight j * 2^W ≤ 1 := by
  refine (mul_le_mul_of_nonneg_right (weight_anti b) (by positivity : (0:ℝ) ≤ 2^W)).trans ?_
  rw [weight,pow_mul,← mul_pow]
  apply pow_le_one₀ (by positivity)
  have v := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1/99) 299
  have e : (2:ℝ) ≤ (1+1/99)^299 := by exact le_trans (by norm_num) v
  refine (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ (99/100:ℝ)^299)).trans_eq ?_
  rw [← mul_pow, show (99/100:ℝ)*(1+1/99)=1 by norm_num,one_pow]

theorem offset_expr {R : Row} (e : P.1 ≤ R.1) (ξ : ℝ) :
    diff (R.1-P.1) P.2 R.2 =
      residual ξ R / 3^(R.1-P.1) - residual ξ P := by
  have v : (3:ℝ)^R.1 = 3^(R.1-P.1)*3^P.1 := by rw [← pow_add,Nat.sub_add_cancel e]
  rw [diff,residual,residual,v,sub_div, mul_assoc,mul_div_cancel_left₀ _ (by positivity)]
  ring

theorem Inside.flux_le (h : Inside a W ξ P) (p : 0 ≤ ξ) :
    flux ⟨P,reference a W ξ⟩ ≤ 1 := by
  let R := reference a W ξ
  let Q : Duo := ⟨P,R⟩
  have l : P.1 ≤ R.1 := h.gap.1
  have b : amplitude Q.see ≤ 2^W := by
    rw [amplitude,offset,show Q.see = sorted P R from rfl,seen_order l]
    simp only [offset_expr l ξ]
    obtain ⟨d,f⟩ := reference_est p a W
    have e : residual ξ R / 3^(R.1-P.1) ≤ 1 :=
      (div_le_self d (one_le_pow₀ (by norm_num))).trans f
    have g := div_nonneg d (by positivity : (0:ℝ) ≤ 3^(R.1-P.1))
    have v : (1:ℝ) ≤ 2^W := one_le_pow₀ (by norm_num)
    apply (sqrt_le_left (by positivity)).mpr
    apply (abs_le.mpr _).trans (show (2:ℝ)^W ≤ (2^W)^2 by nlinarith)
    change 0 ≤ residual ξ R / 3^(R.1-P.1) at g
    constructor <;> linarith only [v,e,g,h.start,h.stop]
  exact (mul_le_mul_of_nonneg_left b (weight_pos Q.see.gap).le).trans
    (weight_decay h.gap.2.1)

end
end ConjectureLab.Collatz.Tilt
