module

public import ConjectureLab.CollatzLinearRouteAtoms
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The zero suffix and the first nonzero carry from below
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearRoute

open Finset Route Real
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t l d r : ℕ} {a : Bool} {w v u : List Bool}
variable {e f : List ℤ} {z : ℝ}
def beginZeros : List ℤ → ℕ
  | [] => 0
  | c::e => if c=0 then beginZeros e+1 else 0

def trail (e : List ℤ) := beginZeros e.reverse

theorem trail_nil : trail [] = 0 := rfl

theorem trail_last (e : List ℤ) (c : ℤ) :
    trail (e++[c]) = if c=0 then trail e+1 else 0 := by
  simp only [trail,List.reverse_append,List.reverse_singleton,List.singleton_append,beginZeros]

theorem trail_le (e : List ℤ) : trail e ≤ e.length := by
  induction e using List.reverseRecOn with
  | nil => exact le_rfl
  | append_singleton e c ih =>
    rw [trail_last,List.length_append,List.length_singleton]
    split <;> omega

theorem trail_full (h : trail e = e.length) : e = List.replicate e.length 0 := by
  induction e using List.reverseRecOn with
  | nil => rfl
  | append_singleton e c ih =>
    rw [trail_last,List.length_append,List.length_singleton] at h
    split at h
    · rename_i hc
      rw [List.length_append,List.length_singleton,List.replicate_succ',hc]
      exact congrArg (· ++ [0]) (ih (by omega))
    omega

theorem trail_append (e f : List ℤ) :
    trail (e++f) = if trail f=f.length then trail e+f.length else trail f := by
  induction f using List.reverseRecOn with
  | nil => simp [trail_nil]
  | append_singleton f c ih =>
    rw [← List.append_assoc,trail_last,ih,trail_last,List.length_append,List.length_singleton]
    split_ifs <;> omega

theorem trail_split (g : trail (e++f) = f.length) :
    f = List.replicate f.length 0 ∧ trail e=0 := by
  rw [trail_append] at g
  split at g
  · exact ⟨trail_full (by assumption),by omega⟩
  contradiction

theorem trail_keep (e : List ℤ) (l : trail f < f.length) : trail (e++f)=trail f :=
  (trail_append e f).trans (ite_eq_right l.ne)

theorem trail_marks (l : 0 < e.length) (q : trail e=0) : 1 ≤ marks e := by
  induction e using List.reverseRecOn with
  | nil => simp at l
  | append_singleton e c _ =>
    rw [trail_last] at q
    have h : c ≠ 0 := by intro a; simp [a] at q
    rw [marks_add,marks_cons,ite_eq_right h]
    omega

end
end ConjectureLab.Collatz.LinearRoute
