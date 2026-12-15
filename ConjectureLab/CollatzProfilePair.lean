module

public import ConjectureLab.CollatzProfileVariation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact increment and clock identities for adjacent optimal sources
-/

@[expose] public section
namespace ConjectureLab.Collatz.Profiles

open Finset Filter Partners Frontier Savings Spectrum DyadicMin Increments InverseMass Periods
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

variable {c : ℤ}

theorem at_odd (p : 0 < n) (c : ℤ) :
    ∃ d t s z, 0 < d ∧ Pair d t s (source n (c+1)) (source n c) z := by
  obtain ⟨B,h⟩ := eventually_atTop.mp (adjacent p c)
  obtain ⟨i,z,r⟩ := read_exists p B
  have f := path_to_odd p r.1 r.2
  have l := f.2.symm.trans_le (oddSteps_le _ _)
  obtain ⟨e,_,⟨s,a⟩,t,b⟩ := h i l
  rw [f.1] at a b
  exact ⟨_,t,s,z,e,r.2,b,a⟩

theorem price_ratio (r : Pair d t s x y z) :
    3 * 2^s * survival y = 2^t * survival x := by
  rw [← gain_balance r.longer.path,← gain_balance r.shorter.path,gain,gain,pow_succ']
  field_simp

theorem pair_change (r : Pair d t s x y z) :
    3 * (mark x - mark y) = survival x * Increments.increment d x := by
  apply mul_left_cancel₀ (show (2:ℝ)^s ≠ 0 by positivity)
  have a := congrArg (fun v : ℝ => v * y) (price_ratio r)
  have b := congrArg (fun v => v * survival x) r.signed
  rw [mark,mark]
  linarith only [a,b]

def Linked (x y : ℕ) : Prop := 3*x+1 = 2*y ∨ 3*x+1 = 4*y

theorem linked_price (o : ¬2 ∣ x) (r : Linked x y) :
    3 * (mark x - mark y) = survival x := by
  have q : 2*shortcut x = 3*x+1 := by simp [shortcut,show x%2=1 by omega]; omega
  have f : 2 * survival x = 3 * survival (shortcut x) := by
    simpa only [pow_one,show oddSteps 1 x = 1 by
      simp [oddSteps,show x%2=1 by omega]] using survival_balance x
  rw [mark,mark]
  rcases r with e|e
  · rw [show shortcut x = y by omega] at f
    have b : 3*(x:ℝ)+1 = 2*y := by exact_mod_cast e
    linarith only [congrArg (fun v => v * survival x) b,congrArg (fun v : ℝ => v * y) f]
  rw [show shortcut x = 2*y by omega] at f
  have g := ((balance_iff 1 survival).mp survival_balance y).1
  rw [pow_one] at g
  have b : 3*(x:ℝ)+1 = 4*y := by exact_mod_cast e
  linarith only [congrArg (fun v => v * survival x) b,
    congrArg (fun v : ℝ => v * y) f,congrArg (fun v : ℝ => v * y) g]

end
end ConjectureLab.Collatz.Profiles
