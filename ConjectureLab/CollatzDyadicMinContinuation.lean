module

public import ConjectureLab.CollatzDyadicMinSaving
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Last steps and prefixes of optimal paths
-/

@[expose] public section
namespace ConjectureLab.Collatz.DyadicMin

open Finset Filter Partners Frontier Savings Spectrum
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


theorem optimal_prefix (a : Optimal (d+j) (t+s) x y) (p : Path t d x z)
    (b : Path s j z y) : Optimal d t x z := by
  refine ⟨a.odd,p,?_⟩
  intro i u q
  have h := a.least (q.join b)
  rw [add_comm i,add_comm t,pow_add,pow_add,mul_assoc,mul_assoc] at h
  exact Nat.le_of_mul_le_mul_left h (by positivity)

theorem gap_path (p : 0 < k) (e : 3*z+1 = 2^k*y) : Path k 1 z y := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  rw [pow_succ',mul_assoc] at e
  have a : Path 1 1 z (2^i*y) := by
    simp [Partners.Path,orbit,oddSteps,shortcut,show z%2=1 by omega,e]
  simpa only [Nat.one_add,Nat.add_zero] using a.join (halves i y)

theorem end_even (a : Optimal (d+1) t x (2*y)) (b : y%3 ≠ 2) :
    Optimal (d+1) (t+1) x y := by
  refine ⟨a.odd,?_,?_⟩
  · exact Census.mem.mp (Census.last_step.mpr (.inl (Census.mem.mpr a.path)))
  intro s w q
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero
    (show s ≠ 0 from (Nat.succ_pos d |>.trans_le (q.2.symm.trans_le (oddSteps_le _ _))).ne')
  have p := Census.mem.mp ((Census.last_step.mp (Census.mem.mpr q)).resolve_right
    (fun h => b h.1))
  rw [pow_succ',pow_succ',mul_assoc,mul_assoc]
  exact Nat.mul_le_mul_left _ (a.least p)

theorem earlier (a : Optimal (d+1) (t+s) x y) (r : Read d x t z)
    (p : 0 < s) (e : 3*z+1 = 2^s*y) :
    Optimal d t x z :=
  optimal_prefix a (path_to_odd (by have := a.odd; omega) r.1 r.2) (gap_path p e)

theorem read_next (r : Read d x t z) (e : 3*z+1 = 2^s*y) (o : ¬2 ∣ y) :
    Read (d+1) x (t+s) y := by
  refine ⟨?_,o⟩
  rw [Minima.read_step r,e,pow_add,mul_assoc]

end
end ConjectureLab.Collatz.DyadicMin
