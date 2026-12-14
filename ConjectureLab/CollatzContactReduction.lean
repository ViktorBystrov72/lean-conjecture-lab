module

public import ConjectureLab.CollatzContactTransport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# One recurrence for every lift of a rejected class
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Contacts

noncomputable section

open Finset Filter Partners Savings OddMass InverseMass Minima Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

open Delays

/-- Along a failed class the competing stride is positive and no
greater than the original stride. Both first visits share a suffix. -/
structure Reduction (P x t j z s i A : ℕ) : Prop where
  pos : 0 < z
  lt : z < x
  stride : 0 < A ∧ A ≤ P
  smaller : ∀ n : ℕ, A*n+z < P*n+x
  dates : ∀ n D : ℕ, Arrival (P*n+x) D ↔
    ∃ N, Arrival (A*n+z) N ∧ D+s+i=N+t+j

theorem reduce_at (p : Path t j x y) (u : 2 < y) (b : 2^t*3^h ≤ x)
    (f : ¬ Pass t h x) :
    ∃ z s i, i ≤ j+h ∧ s ≤ t+2*h ∧ Path s i z y ∧
      Reduction (2^t*3^h) x t j z s i (index (j+h) s i) := by
  obtain ⟨z,s,i,q,l,e⟩ := cheapest_exists (j+h) y
  have high := high_target b
  rw [p.1,p.2] at high
  have w := e.best q l high
  have m := w.maximal p (Nat.le_add_right _ h)
  have lt : z < x := by
    by_contra! a
    apply f
    rw [pass_iff b,p.1,p.2]
    exact fun _ _ _ r g => a.trans (e r g)
  have g : index (j+h) t j = 2^t*3^h := by rw [index,Nat.add_sub_cancel_left]
  have r : index (j+h) s i ≤ 2^t*3^h := by
    rw [← g]
    exact le_of_not_gt fun k => m.not_gt ((gain_iff l (Nat.le_add_right j h)).mpr k)
  refine ⟨z,s,i,l,time_bound l m,q,Peaks.source_pos (by omega) q.1,lt,
    ⟨index_pos _ _ _,r⟩,fun n => Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right n r) lt,?_⟩
  intro n D
  rw [← g]
  exact transfer (shift_path p (Nat.le_add_right j h) n) (shift_path q l n)
    (lt_of_lt_of_le u (Nat.le_add_left _ _))

theorem reduce_class (f : ¬ Pass t h r) (p : 3 ≤ a) :
    let P := 2^t*3^h
    let x := P*a+r
    let j := oddSteps t r
    ∃ z s i, i ≤ j+h ∧ s ≤ t+2*h ∧
      Reduction P x t j z s i (index (j+h) s i) := by
  have q := shift_path (show Path t (oddSteps t r) r (orbit shortcut t r) from ⟨rfl,rfl⟩)
    (Nat.le_add_right _ h) a
  rw [index,Nat.add_sub_cancel_left] at q
  have u := Nat.le_mul_of_pos_left a (show 0 < 3^(oddSteps t r+h) by positivity)
  obtain ⟨z,s,i,b,l,_,e⟩ := reduce_at (h := h) q (by omega)
    (le_trans (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_add_right _ _))
    (mt (pass_shift a).mp f)
  exact ⟨z,s,i,b,l,e⟩

end
end Contacts
end ConjectureLab.Collatz
