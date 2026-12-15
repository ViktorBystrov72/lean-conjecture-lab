module

public import ConjectureLab.CollatzRouteTone
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform contraction away from the central arc
-/

@[expose] public section
namespace ConjectureLab.Collatz.Route

open Finset
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t : ℕ} {a : Bool} {w v : List Bool}

open Real

open Mixing
open scoped ComplexConjugate

def turn (t : ℝ) := Complex.exp (t*(2*π*Complex.I))

theorem turn_norm (t : ℝ) : ‖turn t‖ = 1 := by
  rw [turn,← mul_assoc]
  exact_mod_cast Complex.norm_exp_ofReal_mul_I (t*(2*π))

theorem turn_ne {t : ℝ} (l : -1 < t) (u : t < 1) (p : t ≠ 0) : turn t ≠ 1 := by
  intro h
  obtain ⟨i,hi⟩ := Complex.exp_eq_one_iff.mp h
  have q : (2:ℂ)*π*Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr pi_pos.ne'))
      Complex.I_ne_zero
  have a : t = (i:ℝ) := by exact_mod_cast mul_right_cancel₀ q hi
  rw [a] at l u p
  have b : -1 < i := by exact_mod_cast l
  have c : i < 1 := by exact_mod_cast u
  exact p (by rw [show i = 0 by omega]; simp)

def arc : Set ℝ := Set.Icc (-1/2) (1/2) ∩ {t | 1/2^166 ≤ |t|}

theorem arc_compact : IsCompact arc :=
  isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)

theorem away : ∃ r : ℝ, 1/2 ≤ r ∧ r < 1 ∧
    ∀ t ∈ arc, (‖1+turn t‖+25)/27 ≤ r^2 := by
  have ne : arc.Nonempty := ⟨1/2,by norm_num [arc]⟩
  have c : Continuous (fun t => ‖1+turn t‖) := by unfold turn; fun_prop
  obtain ⟨t,ht,hm⟩ := arc_compact.exists_isMaxOn ne c.continuousOn
  obtain ⟨⟨l,u⟩,p⟩ := ht
  change (1:ℝ)/2^166 ≤ |t| at p
  have f := turn_ne (t := t) (by linarith) (by linarith)
    (by rintro rfl; norm_num at p)
  have g := strict_pair (turn_norm t) f
  let z := (‖1+turn t‖+25)/27
  refine ⟨(1+z)/2,?_,?_,?_⟩
  · unfold z
    linarith [norm_nonneg (1+turn t)]
  · unfold z
    linarith
  intro s hs
  have a : ‖1+turn s‖ ≤ ‖1+turn t‖ := hm hs
  have b : (‖1+turn s‖+25)/27 ≤ z := by unfold z; linarith
  nlinarith only [b,sq_nonneg (1-z)]

end
end ConjectureLab.Collatz.Route
