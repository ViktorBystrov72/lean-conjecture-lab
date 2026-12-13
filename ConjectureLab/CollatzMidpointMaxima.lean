module

public import ConjectureLab.CollatzMidpointOptimal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Maximum weight is equivalent to pathwise optimality on escape

Weak comparisons suffice to force isolation. Conversely, a maximal
positive weight separates every other pair by a common positive gap.
The comparison is between paths to the same endpoint.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Midpoints

noncomputable section

open Finset Filter Partners Savings Frontier

variable {a b c d e f g h i j k l m n p q r s t u v w x y z D B N : ℕ}

open InverseMass

def Optimal (n : ℕ) : Prop :=
  ∀ ⦃t u y i j x⦄, Path t u n y → Path i j x y → gain i j ≤ gain t u

theorem Dominant.optimal {r : ℝ} (a : Dominant n r) (l : r ≤ 1) : Optimal n := by
  intro t u y i j x h b
  by_cases e : t ≠ i ∨ u ≠ j
  · exact (a h b e).trans (mul_le_of_le_one_left (gain_pos _ _).le l)
  push Not at e
  rw [e.1,e.2]

theorem Optimal.isolated (pn : 0 < n) (a : Optimal n) : Isolated n := by
  intro t u m
  obtain ⟨x,z,d,i,y,_,_,_,l,c,r⟩ := m.paths pn
  have f := a c l
  have g := a c r
  rw [gain_add] at f
  rw [gain_add t u (t+i)] at g
  have h := le_of_mul_le_mul_right (by simpa only [one_mul] using f :
    1*gain i d ≤ gain t u*gain i d) (gain_pos _ _)
  have k := le_of_mul_le_mul_right (by simpa only [one_mul] using g :
    gain t u*gain (t+i) (u+d) ≤ 1*gain (t+i) (u+d)) (gain_pos _ _)
  exact gain_eq (show gain t u = gain 0 0 by simpa [gain] using k.antisymm h)

theorem Optimal.strongest (a : Optimal n) : Strongest n := by
  rintro x _ ⟨t,i,e⟩
  have l : Path t (oddSteps t n) n (orbit shortcut t n) := ⟨rfl,rfl⟩
  have r : Path i (oddSteps i x) x (orbit shortcut t n) := ⟨e.symm,rfl⟩
  rw [← gain_balance r,← gain_balance l]
  exact mul_le_mul_of_nonneg_right (a l r) (survival_bounds _).1

theorem optimal_iff (pn : 0 < n) : Optimal n ↔ InjectiveOrbit n ∧ Strongest n := by
  refine ⟨fun h => ⟨(h.isolated pn).escape pn,h.strongest⟩,?_⟩
  rintro ⟨inj,m⟩
  obtain ⟨_,_,l,a⟩ := dominant pn inj m
  exact a.optimal l.le

theorem linked_escape (pn : 0 < n) (px : 0 < x) (e : Linked n x)
    (inj : InjectiveOrbit x) : InjectiveOrbit n := by
  obtain ⟨t,i,h⟩ := e
  have l : Path t (oddSteps t n) n (orbit shortcut t n) := ⟨rfl,rfl⟩
  have r : Path i (oddSteps i x) x (orbit shortcut t n) := ⟨h.symm,rfl⟩
  have p := (survival_positive_iff px).mpr inj
  rw [← gain_balance r] at p
  apply (survival_positive_iff pn).mp
  rw [← gain_balance l]
  exact mul_pos (gain_pos _ _) (pos_of_mul_pos_right p (gain_pos _ _).le)

theorem escape_iff_dominant (pn : 0 < n) :
    InjectiveOrbit n ↔ ∃ x, 0 < x ∧ Linked n x ∧
      ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ Dominant x r := by
  constructor
  · intro inj
    obtain ⟨x,px,e,_,m,f⟩ := maximal pn inj
    have a : Strongest x := fun y py b => m y py (e.trans b)
    exact ⟨x,px,e,dominant px (f.escape px) a⟩
  rintro ⟨x,px,e,_,_,l,f⟩
  exact linked_escape pn px e (((f.optimal l.le).isolated px).escape px)

theorem no_escape_iff_rival :
    NoEscape ↔ ∀ n, 0 < n → ∃ t u y i j x,
      Path t u n y ∧ Path i j x y ∧ gain t u < gain i j := by
  constructor
  · intro no n pn
    have h : ¬Optimal n := fun a => no n pn ((a.isolated pn).escape pn)
    unfold Optimal at h
    push Not at h
    exact h
  intro f n pn inj
  obtain ⟨x,px,_,_,_,l,a⟩ := (escape_iff_dominant pn).mp inj
  obtain ⟨_,_,_,_,_,_,p,q,h⟩ := f x px
  exact h.not_ge (a.optimal l.le p q)

end
end Midpoints
end ConjectureLab.Collatz
