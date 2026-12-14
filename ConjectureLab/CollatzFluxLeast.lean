module

public import ConjectureLab.CollatzFluxFloor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The least start that ever exceeds a height

Allow time zero. The cutoff B always has B+1 as a candidate.
The least start has a first crossing whose entire path stays
above or at the start, including its intermediate vertices.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Flux

noncomputable section

open Finset Filter Partners Savings Frontier

variable {a b c d e f g h i j k l m n p q r s t u v w x y z D B N : ℕ}

open InverseMass

open Midpoints

variable {H : ℕ} {A : Finset ℕ}

open Peaks

variable {F G : ℕ → ℝ} {α β : ℝ}

variable {C : Finset ℕ}

def Above (B x : ℕ) : Prop := 0 < x ∧ ∃ i, B < orbit shortcut i x

theorem above_exists (B : ℕ) : ∃ x, Above B x :=
  ⟨B+1,Nat.succ_pos _,0,Nat.lt_succ_self _⟩

open Classical in
def least (B : ℕ) := Nat.find (above_exists B)

theorem least_spec (B : ℕ) : Above B (least B) := by
  classical
  exact Nat.find_spec (above_exists B)

theorem least_pos (B : ℕ) : 0 < least B := (least_spec B).1

theorem Above.lower (a : Above B x) : least B ≤ x := by
  classical
  exact Nat.find_min' (above_exists B) a

theorem least_le (B : ℕ) : least B ≤ B+1 :=
  Above.lower ⟨Nat.succ_pos B,0,Nat.lt_succ_self _⟩

theorem least_mono : Monotone least := by
  intro i j h
  obtain ⟨p,t,e⟩ := least_spec j
  exact Above.lower ⟨p,t,h.trans_lt e⟩

theorem least_cross (B : ℕ) : ∃ t, Crossing B (least B) t := by
  obtain ⟨p,t,h⟩ := least_spec B
  obtain ⟨i,_,g⟩ := cross_by p h
  exact ⟨_,g⟩

theorem least_floor (h : Crossing B (least B) t) (l : i ≤ t) :
    least B ≤ orbit shortcut i (least B) := by
  refine Above.lower ⟨shortcut_positive h.pos i,t-i,?_⟩
  rw [← shortcut_orbit_add,Nat.add_sub_of_le l]
  exact h.high

theorem crest_above (B : ℕ) : crest B ≤ supply (least B) := by
  obtain ⟨y,h,e⟩ := (exact_tail B).1
  have py := Nat.zero_lt_of_lt h
  have a : Above B (root y) := ⟨root_pos py,clock y,by rwa [read py]⟩
  rw [← e,full_origin py]
  exact (((carried_strict a.1).antitone (Nat.zero_le _)).trans_eq (carried_start _)).trans
    (supply_anti (least_pos B) a.lower)

theorem least_optimum (B : ℕ) : optimum B ≤ 1/(least B:ℝ) := by
  have p := least_pos B
  have l := least_le B
  have h := optimum_upper (show least B - 1 ≤ B by omega) (by
    intro x z t a
    have q : Above B z := ⟨a.path.1,t+1,a.above⟩
    have f := q.lower
    omega)
  rw [← Nat.cast_add_one,Nat.sub_add_cancel p] at h
  exact h

theorem crest_below (l : 32^k ≤ least B) :
    (1/(((least B:ℝ)+1)*Real.exp (1300*(243/256:ℝ)^k)))^2 ≤ crest B := by
  obtain ⟨t,h⟩ := least_cross B
  exact (carried_lower h.earlier h.pos
    (fun _ a => l.trans (least_floor h a.le))).trans (path_le_crest h.pos h.high)

end
end Flux
end ConjectureLab.Collatz
