module

public import ConjectureLab.CollatzMidpointDiagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Two shortest inverse times at equal distances

At each odd endpoint the existence of a displacement in a finite
row is decided by two inverse prices. Optimizing the time coordinate
gives a comparison of their sum with twice the actual elapsed time.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Midpoints

noncomputable section

open Finset Filter Partners Savings Frontier

variable {a b c d e f g h i j k l m n p q r s t u v w x y z D B N : ℕ}

theorem shorter (a : Path i (u+d) n y) : u+cost d y ≤ i := by
  obtain ⟨j,k,e,c⟩ := oddSteps_suffix (show d ≤ oddSteps i n by rw [a.2]; omega)
  have cnt := oddSteps_add j k n
  rw [← e,a.2,c] at cnt
  have l := oddSteps_le j n
  have v : Path k d (orbit shortcut j n) y := by
    refine ⟨?_,c⟩
    rw [← shortcut_orbit_add,← e,a.1]
  have b := cost_le v
  omega

theorem timed_path (unit : ¬3 ∣ y) (l : cost d y ≤ i) : ∃ a, Path i d a y := by
  obtain ⟨a,h⟩ := cost_spec d unit
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le l
  rw [e,add_comm]
  exact ⟨_,h.pad k⟩

theorem price_iff (pn : 0 < n) (r : Read (u+d) n i y) (hd : 0 < u+d) :
    Row n d t u ↔ t+cost d y ≤ i ∧ cost (u+(u+d)) y ≤ t+i := by
  constructor
  · rintro ⟨⟨a,h⟩,⟨b,g⟩⟩
    have pa := left_pos pn h
    have pb := right_pos pn g
    have l := r.div_iff.mp (show 2^t ∣ orbit grow (u+d) n from ⟨_,h⟩)
    have f : orbit grow d a = 2^(i-t)*y := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos t)
      rw [← h,← mul_assoc,← pow_add,Nat.add_sub_of_le l,r.1]
    rw [r.1,← mul_assoc,← pow_add] at g
    have q := cost_le (path_to_odd pa f r.2)
    exact ⟨by omega,cost_le (path_to_odd pb g r.2)⟩
  rintro ⟨l,q⟩
  have h := r.unit pn hd
  obtain ⟨a,f⟩ := timed_path h (by omega : cost d y ≤ i-t)
  obtain ⟨b,g⟩ := timed_path h q
  refine ⟨⟨a,?_⟩,b,?_⟩
  · rw [image_of_path f,← mul_assoc,← pow_add,Nat.add_sub_of_le (by omega : t ≤ i),r.1]
  rw [image_of_path g,r.1,pow_add,mul_assoc]

theorem prices_iff (pn : 0 < n) (r : Read (u+d) n i y) (hd : 0 < u+d) :
    (∃ t, Row n d t u) ↔ cost d y + cost (u+(u+d)) y ≤ 2*i := by
  have l := shorter (u := u) (d := d) (path_to_odd pn r.1 r.2)
  constructor
  · rintro ⟨t,h⟩
    have v := (price_iff pn r hd).mp h
    omega
  intro h
  exact ⟨i-cost d y,(price_iff pn r hd).mpr (by omega)⟩

theorem scale_read (r : Read d n i y) (k : ℕ) : Read d (2^k*n) (k+i) y :=
  ⟨by rw [grow_scale,r.1,← mul_assoc,← pow_add],r.2⟩

theorem tolerance_iff (pn : 0 < n) (r : Read (u+d) n i y) (hd : 0 < u+d) :
    (∃ t, Row (2^k*n) d t u) ↔ cost d y + cost (u+(u+d)) y ≤ 2*i+2*k := by
  rw [prices_iff (Nat.mul_pos (Nat.two_pow_pos _) pn) (scale_read r k) hd]
  omega

end
end Midpoints
end ConjectureLab.Collatz
