module

public import ConjectureLab.CollatzLinearRouteBudget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Independent pairs of unit predecessors in each six-exponent block
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearRoute

open Finset Route Real
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t l d r : ℕ} {a : Bool} {w v u : List Bool}
variable {e f : List ℤ} {z : ℝ}
variable {s q v₀ : ℕ}

def labels (q : ℕ) := range q ×ˢ (univ : Finset Bool)

def branch (s z : ℕ) (i : ℕ × Bool) := Routing.child i.2 (2^(s+6*i.1)*z)

def exponent (s z : ℕ) (i : ℕ × Bool) :=
  s+6*i.1 + Routing.gap i.2 (2^(s+6*i.1)*z)

theorem span_branch (h : i < q) (s z : ℕ) (c : Bool) :
    s < exponent s z (i,c) ∧ exponent s z (i,c) ≤ s+6*q := by
  obtain ⟨a,b,_⟩ := Routing.rule c (2^(s+6*i)*z)
  simp only [exponent]
  omega

theorem exponent_inj (s z : ℕ) : Function.Injective (exponent s z) := by
  rintro ⟨i,a⟩ ⟨j,c⟩ h
  obtain ⟨p,u,_⟩ := Routing.rule a (2^(s+6*i)*z)
  obtain ⟨q,v,_⟩ := Routing.rule c (2^(s+6*j)*z)
  simp only [exponent] at h
  have d : i=j := by omega
  subst j
  have e := Nat.add_left_cancel h
  cases a <;> cases c
  · rfl
  · exact (Routing.gap_ne _ e).elim
  · exact (Routing.gap_ne _ e.symm).elim
  rfl

theorem branch_eq (a : ¬3 ∣ v₀) (s : ℕ) (i : ℕ × Bool) :
    3*branch s v₀ i+1 = 2^exponent s v₀ i*v₀ := by
  rw [branch,Routing.exact_gap (Frontier.scale_unit a _),exponent,add_comm (s+_),pow_add 2 (Routing.gap _ _),
    mul_assoc]

open Partners

theorem odd_deadline (l : i < j) (p : Path i d x y) (a : Path j d x v₀)
    (o : y%2=1) : False := by
  have q := oddSteps_mono (show i+1 ≤ j from l) x
  rw [oddSteps_add,p.1,p.2,a.2] at q
  simp [oddSteps,o] at q

end
end ConjectureLab.Collatz.LinearRoute
