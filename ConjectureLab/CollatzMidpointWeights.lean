module

public import ConjectureLab.CollatzMidpointPaths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Reciprocal weights for the two outer starts

The two outer paths give reciprocal scale factors. At least
one outer start is as heavy as the central one. It is strictly
heavier for a nonzero displacement on an escaping orbit.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Midpoints

noncomputable section

open Finset Filter Partners Savings Frontier

variable {a b c d e f g h i j k l m n p q r s t u v w x y z D B N : ℕ}

def Linked (x y : ℕ) : Prop := ∃ i j, orbit shortcut i x = orbit shortcut j y

theorem Linked.refl (n : ℕ) : Linked n n := ⟨0,0,rfl⟩

theorem Linked.trans (a : Linked x y) (b : Linked y z) : Linked x z := by
  obtain ⟨i,j,s⟩ := a
  obtain ⟨k,l,t⟩ := b
  refine ⟨i+k,l+j,?_⟩
  rw [shortcut_orbit_add,s,← shortcut_orbit_add,add_comm j,shortcut_orbit_add,
    t,← shortcut_orbit_add]

def factor (t u : ℕ) : ℝ := max ((2:ℝ)^t/3^u) ((3:ℝ)^u/2^t)

theorem one_le_factor (t u : ℕ) : 1 ≤ factor t u := by
  rcases le_total ((3:ℝ)^u) (2^t) with h|h
  · exact le_max_of_le_left ((one_le_div (by positivity)).mpr h)
  exact le_max_of_le_right ((one_le_div (by positivity)).mpr h)

theorem powers_eq (h : 2^t = 3^u) : t = 0 ∧ u = 0 := by
  have z : t = 0 := Nat.eq_zero_of_not_pos fun p => Markers.powers_ne p u h.symm
  rw [z,pow_zero] at h
  exact ⟨z,by
    by_contra a
    exact (one_lt_pow₀ (by decide : 1 < (3:ℕ)) a).ne h⟩

theorem factor_gt (p : 0 < t+u) : 1 < factor t u := by
  have a : (2:ℝ)^t ≠ 3^u := by
    intro e
    obtain ⟨rfl,rfl⟩ := powers_eq (show 2^t = 3^u by exact_mod_cast e)
    omega
  rcases a.lt_or_gt with l|l
  · exact lt_max_of_lt_right ((one_lt_div (by positivity)).mpr l)
  exact lt_max_of_lt_left ((one_lt_div (by positivity)).mpr l)

theorem left_weight (pn : 0 < n) (h : orbit grow (u+d) n = 2^t*orbit grow d a) :
    survival a = (2:ℝ)^t/3^u * survival n := by
  have s : Same (orbit grow u n) (2^t*a) := ⟨d,by rw [← grow_add,h,grow_scale]⟩
  rw [← scale_weight t a,← s.weight (positive pn u)]
  conv_rhs => rw [← iter_weight pn u]
  field_simp

theorem right_weight (pn : 0 < n) (h : orbit grow (u+d) b = 2^t*orbit grow d n) :
    survival b = (3:ℝ)^u/2^t * survival n := by
  have s : Same (orbit grow u b) (2^t*n) := ⟨d,by rw [← grow_add,h,grow_scale]⟩
  have pb := right_pos pn h
  rw [← iter_weight pb u,s.weight (positive pb u)]
  conv_rhs => rw [← scale_weight t n]
  field_simp

theorem Match.outer (h : Match n t u) (pn : 0 < n) :
    ∃ x, 0 < x ∧ Linked n x ∧ survival x = factor t u * survival n := by
  obtain ⟨a,b,d,i,y,pa,pb,_,l,c,r⟩ := h.paths pn
  have e : orbit grow (u+d) n = 2^t*orbit grow d a := by
    rw [image_of_path l,image_of_path c,pow_add,mul_assoc]
  have f : orbit grow (u+(u+d)) b = 2^t*orbit grow (u+d) n := by
    rw [image_of_path r,image_of_path c,pow_add 2 t,mul_assoc]
  unfold factor
  rcases le_total ((3:ℝ)^u/2^t) (2^t/3^u) with m|m
  · rw [max_eq_left m]
    exact ⟨a,pa,⟨_,_,c.1.trans l.1.symm⟩,left_weight pn e⟩
  rw [max_eq_right m]
  exact ⟨b,pb,⟨_,_,c.1.trans r.1.symm⟩,right_weight pn f⟩

end
end Midpoints
end ConjectureLab.Collatz
