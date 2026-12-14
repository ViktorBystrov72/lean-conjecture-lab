module

public import ConjectureLab.CollatzMarkerRecords
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Order at every scale on a circuit with record parameters

Two complementary paths give a two-sided comparison of their
endpoint coordinates. On a record lap no proper segment has enough
multiplicative error to change the sign at any ternary scale.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Markers
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier

variable {p q u v t d e x y a b : ℕ} {A : ℕ → Prop}

theorem powers_ne (hq : 0 < q) (v : ℕ) : 3^v ≠ 2^q := by
  intro eq
  have h : 2 ∣ 3^v := eq.symm ▸ dvd_pow_self 2 hq.ne'
  rw [Nat.dvd_iff_mod_eq_zero,Nat.pow_mod] at h
  simp at h

theorem Record.compare (r : Record p u)
    (_left : Passage A x q d 0 y) (right : Passage A y t e 0 x)
    (length : q+t = p) (count : d+e = u) (short : q < p) (lo : 3^v < 2^q) :
    3^v * (y+1) < 3^d * (x+1) := by
  have bound : 3^e * (y+1) ≤ 2^t * (x+1) := by simpa using right.scale_le
  have best := r.best q short v lo
  rw [← length,← count,pow_add,pow_add,Nat.mul_assoc] at best
  have best := Nat.lt_of_mul_lt_mul_left best
  apply Nat.lt_of_mul_lt_mul_left (a := 3^e)
  calc
    _ = 3^v * (3^e * (y+1)) := by ring
    _ ≤ 3^v * (2^t * (x+1)) := Nat.mul_le_mul_left _ bound
    _ = (2^t*3^v)*(x+1) := by ring
    _ < (3^d*3^e)*(x+1) := Nat.mul_lt_mul_of_pos_right best (Nat.succ_pos _)
    _ = _ := by ring

theorem comparison_high (left : Passage A x q d 0 y) (hi : 2^q < 3^v) :
    3^d*(x+1) < 3^v*(y+1) := by
  have bound : 3^d * (x+1) ≤ 2^q * (y+1) := by simpa using left.scale_le
  exact bound.trans_lt (Nat.mul_lt_mul_of_pos_right hi (Nat.succ_pos _))

theorem Record.sign (r : Record p u)
    (left : Passage A x q d 0 y) (right : Passage A y t e 0 x)
    (length : q+t = p) (count : d+e = u) (short : q < p) (long : 0 < q) (v : ℕ) :
    (3^v < 2^q ∧ 3^v * (y+1) < 3^d * (x+1)) ∨
    (2^q < 3^v ∧ 3^d * (x+1) < 3^v * (y+1)) := by
  rcases lt_or_gt_of_ne (powers_ne long v) with lo | hi
  · exact .inl ⟨lo,r.compare left right length count short lo⟩
  · exact .inr ⟨hi,comparison_high left hi⟩

theorem Record.separated (r : Record p u)
    (left : Passage A x q d 0 y) (right : Passage A y t e 0 x)
    (length : q+t = p) (count : d+e = u) (short : q < p) (long : 0 < q) (a b : ℕ) :
    3^a * (x+1) ≠ 3^b * (y+1) := by
  intro eq
  have cross : 3^a*(3^d*(x+1)) = 3^(d+b)*(y+1) := by
    rw [pow_add, Nat.mul_left_comm (3^a),eq,Nat.mul_assoc]
  rcases le_or_gt a (d+b) with le | gt
  · obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le le
    rw [hv,pow_add,Nat.mul_assoc (3^a) (3^v)] at cross
    have tie := Nat.mul_left_cancel (by positivity) cross
    rcases r.sign left right length count short long v with h | h <;> omega
  · have low : 3^0 < 2^q := by rw [pow_zero]; exact Nat.one_lt_two_pow long.ne'
    have less := r.compare left right length count short low
    rw [pow_zero,one_mul] at less
    have bad := Nat.mul_lt_mul_of_pos_left less (show 0 < 3^a by positivity)
    rw [cross] at bad
    exact not_lt_of_ge (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) gt.le)) bad


end
end Markers
end ConjectureLab.Collatz
