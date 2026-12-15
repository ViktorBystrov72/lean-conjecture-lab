module

public import ConjectureLab.CollatzTiltPowers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One near-linear horizon for every choice of the low bits
-/

@[expose] public section
namespace ConjectureLab.Collatz.Tilt

open Finset Partners Real Synchronization
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W : ℕ}

open Fusion (Run)

/-- Choose the time before choosing the prescribed residue. -/
theorem uniform (p : 0 < q) (e : threshold q ≤ n) :
    ∃ t, n ≤ t ∧ t^q ≤ n^(q+1) ∧
      ∀ b ≤ n, ∀ r < 2^b, ∃ y < 2^t, y%2^b = r ∧
        ∀ x, x ≡ y [MOD 2^t] → Run t x (2^n-1) := by
  obtain ⟨j,h,g,a,v⟩ := choose_scale p e
  have f : 1 ≤ j := le_trans (by positivity : 0 < 2^500) h
  refine ⟨time n j,time_lower f _,v,?_⟩
  intro b u r l
  obtain ⟨y,m,c,d⟩ := scaled_run h g a u l (D := 2^n-1) (by have := Nat.two_pow_pos n; omega)
  exact ⟨y,m,c,fun _ k => d.congr k⟩

theorem near_linear (p : 0 < q) :
    ∀ᶠ n in Filter.atTop, ∃ t : ℕ, n ≤ t ∧ t^q ≤ n^(q+1) ∧
      ∀ b ≤ n, ∀ r < 2^b, ∃ y < 2^t, y%2^b = r ∧
        ∀ x, x ≡ y [MOD 2^t] → Run t x (2^n-1) :=
  Filter.eventually_atTop.2 ⟨threshold q,fun _ h => uniform p h⟩

end
end ConjectureLab.Collatz.Tilt
