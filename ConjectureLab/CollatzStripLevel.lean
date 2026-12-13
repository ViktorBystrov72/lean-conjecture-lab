module

public import ConjectureLab.CollatzWheelEscape
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Fractional returns in the odd clock

The strip consists of inputs whose restored image lies strictly between
two consecutive multiples of a power of two, with the input as quotient.
All comparisons use the numerator of the difference.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace PrefixForest
open Finset

noncomputable section

open Choices Partners Savings Frontier Markers Separation Tally

variable {p u x y z k a b r s t : ℕ}

def Strip (p u x : ℕ) : Prop :=
  2^p*x < orbit grow u x ∧ orbit grow u x < 2^p*(x+1)

def excess (p u x : ℕ) := orbit grow u x - 2^p*x

theorem Strip.pos (h : Strip p u x) : 0 < x := by
  by_contra! le
  have zero : ∀ d, orbit grow d 0 = 0 := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih => simpa [orbit,grow] using ih
  have := h.1
  rw [Nat.eq_zero_of_le_zero le,zero,mul_zero] at this
  omega

theorem Strip.eq (h : Strip p u x) :
    orbit grow u x = 2^p*x + excess p u x :=
  (Nat.add_sub_of_le h.1.le).symm

theorem Strip.bounds (h : Strip p u x) : 0 < excess p u x ∧ excess p u x < 2^p := by
  have a := h.1
  have b := h.2
  rw [mul_add,mul_one] at b
  unfold excess
  omega

theorem Strip.rises (h : Strip p u x) : 0 < u := by
  by_contra! le
  have a := h.1
  rw [Nat.eq_zero_of_le_zero le,orbit] at a
  exact (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).not_gt a

theorem Strip.time (h : Strip p u x) : 0 < p := by
  have a := h.bounds
  by_contra! le
  rw [Nat.eq_zero_of_le_zero le,pow_zero] at a
  omega

theorem Strip.not_dvd (h : Strip p u x) : ¬2^p ∣ orbit grow u x := by
  rintro ⟨w,e⟩
  have a := Nat.lt_of_mul_lt_mul_left (h.1.trans_eq e)
  have b := Nat.lt_of_mul_lt_mul_left (e.symm.trans_lt h.2)
  omega

theorem Strip.shorter (h : Strip p u x) (f : Read u x k y) : k < p := by
  by_contra! le
  apply h.not_dvd
  rw [f.1]
  exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 le) _

theorem Strip.less (h : Strip p u x) : u < p := by
  obtain ⟨k,y,f⟩ := read_exists h.pos u
  have e := (path_to_odd h.pos f.1 f.2).2
  exact e ▸ (oddSteps_le k x).trans_lt (h.shorter f)

theorem Strip.unique (h : Strip p u x) (g : Strip p k x) : u = k := by
  have no {i j : ℕ} (a : Strip p i x) (b : Strip p j x) (l : i < j) : False := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l.le
    have hd : 0 < d := by omega
    have up := grow_lower (orbit grow i x) d
    rw [← grow_add] at up
    have lift := Nat.mul_le_mul_right (orbit grow i x)
      (show 3 ≤ 3^d from Nat.le_self_pow (by omega) 3)
    have small := Nat.mul_le_mul_left (2^p) (show x+1 ≤ 3*x by have := h.pos; omega)
    have big := a.1
    have lt := b.2
    nlinarith only [up,lift,small,big,lt]
  exact le_antisymm (le_of_not_gt (no g h)) (le_of_not_gt (no h g))

theorem double_image (u x : ℕ) : orbit grow u (2*x) = 2*orbit grow u x := by
  simpa only [pow_one] using grow_scale u 1 x

theorem Strip.scale_iff (h : Strip p u x) (a : ℕ) :
    Strip p u (2^a*x) ↔ 2^a * excess p u x < 2^p := by
  unfold Strip
  rw [grow_scale,h.eq,mul_add,mul_left_comm (2^a) (2^p),mul_add (2^p) _ 1,mul_one]
  exact ⟨fun e => Nat.lt_of_add_lt_add_left e.2,fun e =>
    ⟨Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.two_pow_pos _) h.bounds.1),
      Nat.add_lt_add_left e _⟩⟩

theorem excess_scale (p u x a : ℕ) :
    excess p u (2^a*x) = 2^a * excess p u x := by
  unfold excess
  rw [grow_scale,mul_left_comm (2^p),Nat.mul_sub]

theorem Strip.twice (h : Strip p u x) : Strip p u (2*x) ↔ 2*excess p u x < 2^p := by
  simpa only [pow_one] using h.scale_iff 1

theorem Strip.half (h : Strip p u (2*x)) : Strip p u x := by
  unfold Strip at *
  rw [double_image,mul_left_comm (2^p) 2,mul_add,mul_one,mul_left_comm (2^p) 2] at h
  rw [mul_add,mul_one]
  omega

end
end PrefixForest
end ConjectureLab.Collatz
