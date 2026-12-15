module

public import ConjectureLab.CollatzIncrementFull
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite Boolean test for the threshold at an odd source
-/

@[expose] public section
namespace ConjectureLab.Collatz.Increments

open Finset Filter Partners Frontier Savings Spectrum DyadicMin
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

/-- Only candidates whose odd endpoint appears within 4d shortcuts can survive.
At most one such time can have the required odd count and an odd endpoint. -/
def retains (d x : ℕ) : Bool :=
  (List.range (4*d+1)).any fun t =>
    decide (oddSteps t x = d) && decide (orbit shortcut t x % 2 = 1) &&
      scan (4*d) d (orbit shortcut t x) x (2^t)

theorem retains_iff (o : ¬2 ∣ x) : retains d x = true ↔ ¬Drop d x := by
  simp only [retains,List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨t,_,⟨b,e⟩,g⟩
    exact (retain_test (show Path t d x (orbit shortcut t x) from ⟨rfl,b⟩) o (by omega)).mp g
  intro h
  obtain ⟨t,z,r⟩ := read_exists (show 0 < x by omega) d
  have m := (optimal_iff o r).mpr h
  obtain ⟨a,c⟩ := m.path
  exact ⟨t,Nat.lt_succ_of_le (m.time r.2).2,⟨c,by rw [a]; have := r.2; omega⟩,
    by rw [a]; exact (retain_test m.path o r.2).mpr h⟩

theorem cleared_iff : Cleared d n ↔
    ∀ x : Fin n, 1 < x.val → x.val%2 = 1 → retains (d+1) x.val = false := by
  constructor
  · intro h x a o
    exact Bool.eq_false_iff.mpr (fun e =>
      (retains_iff (by omega : ¬2 ∣ x.val)).mp e (h x.val x.isLt a (by omega)))
  intro h x b a o
  have l : retains (d+1) x = false := h ⟨x,b⟩ a (by change x%2 = 1; omega)
  by_contra m
  exact (Bool.eq_false_iff.mp l) ((retains_iff o).mpr m)

theorem Cleared.test (c : Cleared d n) (l : 1 < n) (o : ¬2 ∣ n)
    (e : grow n = 2^k*y) (b : ¬2 ∣ y) :
    maximum d = 1 / n ↔ retains (d+1) n = true ∧ retains d y = true := by
  rw [c.equality (by omega),Live,e,drop_scale (by omega),retains_iff o,retains_iff b]
  simp only [l,o,not_false_eq_true,true_and]

theorem cleared_bound (c : Cleared d n) (p : 0 < n) : maximum d ≤ 1 / n := by
  obtain ⟨x,_,m,_⟩ := maximum_spec d
  exact m.trans_le (c.bound p ((maximum_pos d).trans_eq m)).2

end
end ConjectureLab.Collatz.Increments
