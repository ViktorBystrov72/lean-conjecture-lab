module

public import ConjectureLab.CollatzTiltWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One distribution on the free binary digits for all competing rows
-/

@[expose] public section
namespace ConjectureLab.Collatz.Tilt

open Finset Partners Real Synchronization
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W : ℕ}

variable (θ : Bias) (P : Row)

def combine {α : Type} (A B : Mass α) : Mass α where
  val f := mix θ P (A f) (B f)
  plus _ _ := by rw [A.plus,B.plus,mix_plus]
  scale _ _ := by rw [A.scale,B.scale,mix_scale]
  mono h := mix_mono θ P (A.mono h) (B.mono h)

/-- The reference row alone determines the probabilities. -/
def digits : ℕ → Row → Mass ℕ
  | 0, _ => ⟨fun f => f 0,fun _ _ => rfl,fun _ _ => rfl,fun h => h 0⟩
  | t+1, R => combine θ R
      ((digits t (branch 1 0 R)).map (fun z => 2*z))
      ((digits t (branch 1 1 R)).map (fun z => 2*z+1))

theorem digits_zero (f : ℕ → ℝ) : digits θ 0 P f = f 0 := rfl

theorem digits_succ (t : ℕ) (f : ℕ → ℝ) :
    digits θ (t+1) P f = mix θ P
      (digits θ t (branch 1 0 P) (fun z => f (2*z)))
      (digits θ t (branch 1 1 P) (fun z => f (2*z+1))) := rfl

theorem digits_const (t : ℕ) (c : ℝ) : digits θ t P (fun _ => c) = c := by
  induction t generalizing P with
  | zero => rfl
  | succ t ih => rw [digits_succ,ih,ih,mix_same]

theorem choose_digits (t : ℕ) {f : ℕ → ℝ} {c : ℝ} (h : digits θ t P f < c) :
    ∃ z < 2^t, f z < c := by
  induction t generalizing P f with
  | zero => exact ⟨0,by decide,h⟩
  | succ t ih =>
    rw [digits_succ] at h
    have w {a b : ℝ} (e : mix θ P a b < c) : a < c ∨ b < c := by
      by_contra! k
      exact e.not_ge ((mix_same θ P _).symm.trans_le (mix_mono θ P k.1 k.2))
    rw [pow_succ]
    rcases w h with l|l
    · obtain ⟨z,a,g⟩ := ih _ l
      exact ⟨2*z,by omega,g⟩
    obtain ⟨z,a,g⟩ := ih _ l
    exact ⟨2*z+1,by omega,g⟩

theorem digits_lower (t : ℕ) {f : ℕ → ℝ} (p : ∀ z, 0 ≤ f z) :
    avg t f ≤ 2^t * digits θ t P f := by
  induction t generalizing P f with
  | zero => rw [avg_zero,digits_zero,pow_zero,one_mul]
  | succ t ih =>
    rw [digits_succ,show t+1=1+t by omega,avg_split,avg_one,pow_add]
    simp only [pow_one,add_zero]
    have h (R : Row) (i : ℕ) :
        avg t (fun z => f (2*z+i)) ≤ (2:ℝ)^t * digits θ t R (fun z => f (2*z+i)) :=
      ih R (fun _ => p _)
    have a := h (branch 1 0 P) 0
    simp only [add_zero] at a
    have b (i : ℕ) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (vote_bounds θ P i).1
        ((digits θ t (branch 1 i P)).nonneg (f := fun z => f (2*z+i)) (fun _ => p _)))
      (by positivity : 0 ≤ (2:ℝ)^t)
    have d := b 0
    simp only [add_zero] at d
    unfold mix
    linarith only [a,h (branch 1 1 P) 1,d,b 1]

end
end ConjectureLab.Collatz.Tilt
