module

public import ConjectureLab.CollatzContactIncrement
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Locating a minimal source relative to the first failing depth
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Contacts

noncomputable section

open Finset Filter Partners Savings OddMass InverseMass Minima Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

theorem Breach.cost_to (f : Breach (B+64)) (h : Source (B+64) x)
    (l : 3*j ≤ 2*B) :
    30*(level j x-x) ≤ 11*(B:ℝ) := by
  have v := f.size h
  have e : j < B := by omega
  have u : 0 < (B:ℝ)-j := sub_pos.mpr (by exact_mod_cast e)
  have b : 0 < (B:ℝ) := by exact_mod_cast (show 0 < B by omega)
  have q : (3:ℝ)*j ≤ 2*B := by exact_mod_cast l
  have g : log B-log (B-j:ℝ) ≤ 11/10 := by
    rw [← log_div b.ne' u.ne']
    apply (log_le_log (div_pos b u)
      ((div_le_iff₀ u).mpr (by linarith only [q] : (B:ℝ) ≤ 3*(B-j)))).trans
    linarith only [Real.log_three_lt_d9]
  linarith only [f.harvest h e,mul_le_mul_of_nonneg_left g b.le]

theorem Breach.location (f : Breach (B+64)) (h : Source (B+64) x) :
    3*B ≤ 10*(x+65) := by
  let j := 2*B/3
  have l : 3*j ≤ 2*B := by unfold j; omega
  have u : (2:ℝ)*B ≤ 3*(j:ℝ)+2 := by
    exact_mod_cast (by unfold j; omega : 2*B ≤ 3*j+2)
  have a := f.past j (by omega)
  have v : 3*(B:ℝ) ≤ 10*(x+65) := by
    linarith only [a,normalized_le h.pos j,f.cost_to h l,u]
  exact_mod_cast v

theorem Breach.quarter (f : Breach (B+64)) (h : Source (B+64) x) : B ≤ 4*x := by
  have := f.location h
  have := f.cutoff h
  omega

theorem Breach.floor (f : Breach (B+64)) (h : Source (B+64) x)
    (l : j < B) (p : Path t j x y) : B ≤ j+4*y := by
  have w : (B:ℝ) ≤ 4*x := by exact_mod_cast f.quarter h
  have a := mul_le_mul_of_nonneg_left w (gain_pos t j).le
  have g : (B:ℝ) ≤ j+4*y := by linarith only [f.gain_floor h l p,a,gain_bound p]
  exact_mod_cast g

theorem Breach.prefix (f : Breach (B+64)) (h : Source (B+64) x)
    (l : j+4*2^k ≤ B) (p : Path t j x y) (i : ℕ) (a : i ≤ t) :
    2^k ≤ orbit shortcut i x := by
  let u := oddSteps i x
  have v : u ≤ j := (oddSteps_mono a x).trans_eq p.2
  have b : Path i u x (orbit shortcut i x) := ⟨rfl,rfl⟩
  have z := Nat.two_pow_pos k
  have := f.floor h (show u < B by omega) b
  omega

end
end Contacts
end ConjectureLab.Collatz
