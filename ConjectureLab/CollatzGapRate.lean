module

public import ConjectureLab.CollatzGapEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A subquadratic meeting bound uniform in the initial distance
-/

@[expose] public section
namespace ConjectureLab.Collatz.SparseGap

open Sparse Filter Finset

noncomputable section

open Partners Coalescence

variable {A M d x y t b : ℕ}

/-- For any initial distance at most 2^b, two prefixes which have
not met can extend fewer than d²/M steps beyond b when M is positive. -/
def Fast (M d : ℕ) : Prop :=
  ∀ {x y t b : ℕ}, Nat.dist x y ≤ 2^b → oddSteps t x ≤ d → oddSteps t y ≤ d →
    ¬Meet t x y → M*(t-b) < d^2

theorem fast_of_gap (s : 48*M+1 ≤ A) (l : A ≤ d) (g : NoGap A (d/A+1)) :
    Fast M d := by
  intro x y t b a u v h
  have r : 2*M < d^2 :=
    lt_of_lt_of_le (by omega) (Nat.le_self_pow (by decide : 2 ≠ 0) d)
  by_cases e : b+1 ≤ t
  · have w := short ((oddSteps_mono e _).trans u) ((oddSteps_mono e _).trans v)
      (by rw [pow_succ']; exact Nat.mul_le_mul_left _ a)
    have z := coefficient (by omega : 0 < A) l g w e u v h
    have q := (Nat.mul_le_mul_right (t-(b+1)) (show 48*M ≤ A by omega)).trans_lt z
    rw [mul_assoc] at q
    rw [show t-b = t-(b+1)+1 by omega,Nat.mul_succ]
    omega
  rw [Nat.sub_eq_zero_of_le (by omega : t ≤ b),mul_zero]
  omega

/-- The subspace theorem is a hypothesis, not a new axiom. -/
theorem fast (R : RationalCase) (M : ℕ) : ∀ᶠ d : ℕ in atTop, Fast M d := by
  filter_upwards [ready R (Nat.succ_pos (48*M))] with d a
  exact fast_of_gap le_rfl a.1 a.2

theorem Fast.meet (f : Fast M d) (a : Nat.dist x y ≤ 2^b)
    (u : oddSteps t x ≤ d) (v : oddSteps t y ≤ d) (l : d^2 ≤ M*(t-b)) :
    Meet t x y := by
  by_contra h
  exact l.not_gt (f a u v h)

theorem Fast.adjacent (f : Fast M d) (u : oddSteps t x ≤ d) (v : oddSteps t (x+1) ≤ d)
    (l : d^2 ≤ M*t) : Meet t x (x+1) := by
  exact f.meet (b := 0) (by simp [Nat.dist]) u v (by simpa)

theorem Fast.interval {L : ℕ} (f : Fast M d) (l : d^2 ≤ M*t)
    (u : ∀ i ≤ L, oddSteps t (x+i) ≤ d) : Fusion.Run t x L := by
  intro i p
  induction i with
  | zero => exact ⟨rfl,rfl⟩
  | succ j ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    obtain ⟨r,s⟩ := f.adjacent (u j (by omega)) (by rw [add_assoc]; exact u (j+1) p) l
    exact ⟨a.trans r,b.trans s⟩

end
end ConjectureLab.Collatz.SparseGap
