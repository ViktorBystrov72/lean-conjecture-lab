module

public import ConjectureLab.CollatzReturnModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Thresholds for all prefix counts

The point at which the j-th count changes is the distance from
j times the angle to the next integer. It is itself represented
by a rational point in multiplicative coordinates.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace ReturnRotation
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers Separation Tally Transitions Itinerary

def upper (j : ℕ) := ⌈j*angle⌉₊

def border (j : ℕ) := (upper j:ℝ)-j*angle

variable {n i j : ℕ} {r : ℝ}

theorem border_zero : border 0 = 0 := by simp [border,upper]

theorem border_mem (j : ℕ) : 0 ≤ border j ∧ border j < 1 := by
  have p := angle_pos
  exact ⟨sub_nonneg.mpr (Nat.le_ceil _),sub_lt_iff_lt_add'.mpr
    (Nat.ceil_lt_add_one (by positivity))⟩

theorem borders_distinct (lt : i < j) : border i ≠ border j := by
  intro eq
  have le : upper i ≤ upper j := Nat.ceil_mono (mul_le_mul_of_nonneg_right
    (by exact_mod_cast lt.le) angle_pos.le)
  apply angle_ne (Nat.sub_pos_of_lt lt) (upper j-upper i)
  rw [Nat.cast_sub lt.le,Nat.cast_sub le]
  unfold border at eq
  linarith only [eq]

theorem border_injective : Function.Injective border := by
  intro i j eq
  rcases lt_trichotomy i j with l|e|l
  · exact (borders_distinct l eq).elim
  · exact e
  · exact (borders_distinct l eq.symm).elim

theorem rational_border (j : ℕ) : ∃ x, Domain x ∧ point x = border j := by
  let z := radix^upper j/stride^j
  have a := radix_pos
  have b := stride_pos
  have zp : (0:ℝ) < z := by exact_mod_cast (show 0 < z by unfold z; positivity)
  have e : Real.log (z:ℝ) = border j * width := by
    unfold z border angle
    push_cast
    rw [Real.log_div (by exact_mod_cast pow_ne_zero _ a.ne')
        (by exact_mod_cast pow_ne_zero _ b.ne'),Real.log_pow,Real.log_pow,sub_mul,mul_assoc,
      div_mul_cancel₀ _ width_pos.ne']
    rfl
  have z1 : 1 ≤ (z:ℝ) := by
    rw [← Real.log_nonneg_iff zp,e]
    exact mul_nonneg (border_mem _).1 width_pos.le
  have z2 : (z:ℝ) < radix := by
    rw [← Real.log_lt_log_iff zp (by exact_mod_cast a),e]
    exact mul_lt_of_lt_one_left width_pos (border_mem _).2
  obtain ⟨x,u,v⟩ := coord_surjective (z := z) ⟨by exact_mod_cast z1,by exact_mod_cast z2⟩
  exact ⟨x,u,by rw [point,v,e,mul_div_cancel_right₀ _ width_pos.ne']⟩

theorem threshold (q : 0 ≤ r) (p : r < 1) (j : ℕ) :
    (⌊j*angle+r⌋₊:ℝ)+1-(upper j:ℝ) = if border j ≤ r then 1 else 0 := by
  have ap := angle_pos
  have lo := Nat.floor_le (show 0 ≤ j*angle+r by positivity)
  have hi := Nat.lt_floor_add_one (j*angle+r)
  obtain ⟨u,v⟩ := border_mem j
  have le : ⌊j*angle+r⌋₊ ≤ upper j := Nat.le_of_lt_succ
    ((Nat.floor_lt (by positivity)).mpr (by push_cast; unfold border at u; linarith))
  have lt : upper j ≤ ⌊j*angle+r⌋₊+1 := Nat.le_of_lt_succ (by
    apply Nat.cast_lt (α := ℝ) |>.mp
    push_cast
    unfold border at v
    linarith)
  split
  next h =>
    have a : upper j ≤ ⌊j*angle+r⌋₊ := Nat.le_floor (by unfold border at h; linarith)
    rw [le_antisymm le a]
    ring
  next h =>
    have a : ⌊j*angle+r⌋₊ < upper j := (Nat.floor_lt (by positivity)).mpr
      (by unfold border at h; linarith)
    rw [show upper j = ⌊j*angle+r⌋₊+1 by omega,Nat.cast_add_one]
    ring


end
end ReturnRotation
end ConjectureLab.Collatz
