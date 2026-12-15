module

public import ConjectureLab.CollatzDyadicMinBranches
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact one-step loss of surviving mass
-/

@[expose] public section
namespace ConjectureLab.Collatz.DyadicMin

open Finset Filter Partners Frontier Savings Spectrum
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


open SlopeLaw

theorem geometric (t n : ℕ) : ∑ k ∈ Icc 1 n, 1/(2:ℝ)^(t+k) =
    1/2^t - 1/2^(t+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega) _,ih,← add_assoc,pow_succ]
    ring

theorem loss (h : 0 < d) :
    density d - density (d+1) =
      ∑ v ∈ units d, 1/(2:ℝ)^(clock d v+width d v) := by
  have e := distribution h (fun k => 1/(2:ℝ)^k)
  simp only [geometric,sum_sub_distrib] at e
  rw [density,density,e]
  ring

theorem strict (h : 0 < d) : density (d+1) < density d := by
  rw [← sub_pos,loss h]
  apply sum_pos (fun _ _ => by positivity)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  rw [← card_pos,Census.unit_card]
  positivity

theorem threshold (h : 0 < d) (o : ¬2 ∣ x) (r : Read d x t z)
    (p : 0 < k) (e : 3*z+1 = 2^k*y) (b : ¬2 ∣ y) :
    ¬Drop (d+1) x ↔ ¬Drop d x ∧ k ≤ width d (z % 3^d) := by
  rw [next_test h o r p e b,allowed_iff]
  simp only [show 1 ≤ k from p,true_and]

end
end ConjectureLab.Collatz.DyadicMin
