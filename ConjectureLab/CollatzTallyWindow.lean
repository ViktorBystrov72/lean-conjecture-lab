module

public import ConjectureLab.CollatzTallyGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A finite certificate for universal window bounds

One inequality per reference phase suffices to force more than N
visits. The tested path may choose freely at every odd input.
Only its t input heights need a lower bound.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Tally
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers Separation

variable {X Y : ℕ → ℕ} {p u M t N : ℕ}

def Row (X : ℕ → ℕ) (p u M t N i j h : ℕ) : Prop :=
  j < p ∧ p*weight X j + i*u + t*u + N+1 = p*weight X i + j*u+p*h ∧
  3^h*(M+1)^t*(X i+1) ≤ (2*M)^t*(X j+1)

theorem window (c : Base X p u) (pos : 0 < M) (large : High X p M)
    (rows : ∀ i < p, ∃ j h, Row X p u M t N i j h)
    (hi : ∀ k < t, M ≤ Y k) (walk : ∀ k < t, Allowed (Y k) (Y (k+1))) :
    N < (times X p Y t).card := by
  rw [← size c]
  by_contra! bad
  have high (k : ℕ) (lk : k < t) : High X p (Y k) :=
    fun i li => (large i li).trans (Nat.mul_le_mul_left _ (hi k lk))
  have log := count c.toLap high walk
  obtain ⟨i,li,a,b,e⟩ := sector c (potential X p (Y 0))
  obtain ⟨j,h,lj,num,cert⟩ := rows i li
  have before : 3^a*(Y 0+1) ≤ 3^b*(X i+1) := (potential_order li).mpr e.le
  have after : 3^(b+weight Y t)*(X j+1) < 3^(a+h)*(Y t+1) := by
    apply lt_of_not_ge
    rw [potential_order lj,Nat.mul_add,Nat.mul_add]
    have := level c li.le
    have := level c lj.le
    omega
  exact bracket pos before after (upper hi walk) cert

end
end Tally
end ConjectureLab.Collatz
