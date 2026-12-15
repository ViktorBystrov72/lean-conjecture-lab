module

public import ConjectureLab.CollatzDyadicMinExist
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transport of the optimizer along ternary progressions
-/

@[expose] public section
namespace ConjectureLab.Collatz.DyadicMin

open Finset Filter Partners Frontier Savings Spectrum
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


theorem translate (p : Path t d x z) (i : ℕ) :
    Path t d (2^t*i+x) (3^d*i+z) := by
  exact ⟨by rw [orbit_shortcut_affine,p.2,p.1],by rw [oddSteps_affine,p.2]⟩

theorem retract (p : Path t d x (3^d*i+z)) :
    ∃ y, Path t d y z ∧ x = 2^t*i+y := by
  obtain ⟨y,q,e⟩ := transplant p (show 3^d*i+z ≡ z [MOD 3^d] by
    unfold Nat.ModEq
    rw [Nat.mul_add_mod])
  refine ⟨y,q,Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3^d) ?_⟩
  linarith only [e]

theorem odd_shift (p : 0 < t) : (¬2 ∣ 2^t*i+x) ↔ ¬2 ∣ x := by
  have h : 2 ∣ 2^t*i := dvd_mul_of_dvd_left (dvd_pow_self _ p.ne') _
  omega

theorem transfer (p : 0 < t) :
    Optimal d t (2^t*i+x) (3^d*i+z) ↔ Optimal d t x z := by
  constructor
  · intro a
    obtain ⟨y,q,e⟩ := retract a.path
    obtain rfl := Nat.add_left_cancel e
    refine ⟨(odd_shift p).mp a.odd,q,?_⟩
    intro s w b
    linarith only [a.least (translate b i)]
  intro a
  refine ⟨(odd_shift p).mpr a.odd,translate a.path i,?_⟩
  intro s w b
  obtain ⟨y,q,rfl⟩ := retract b
  linarith only [a.least q]

theorem Optimal.block (a : Optimal d t x z) : x / 2^t = z / 3^d := by
  have h := (shortcut_digit_split t x).2.2
  rwa [a.path.1,a.path.2] at h

theorem Optimal.reduce (a : Optimal d t x z) (l : 0 < d) :
    Optimal d t (x % 2^t) (z % 3^d) := by
  have p := l.trans_le (a.path.2.symm.trans_le (oddSteps_le _ _))
  apply (transfer (i := x / 2^t) p).mp
  rwa [Nat.div_add_mod,a.block,Nat.div_add_mod]

end
end ConjectureLab.Collatz.DyadicMin
