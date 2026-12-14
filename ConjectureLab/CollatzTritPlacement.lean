module

public import ConjectureLab.CollatzTritSharp
public import ConjectureLab.CollatzItineraryHeads
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prescribing a leading ternary string on an entire inverse branch
-/

@[expose] public section
namespace ConjectureLab.Collatz.LeadTrit

open Filter Finset Delays Rounding

noncomputable section

variable {x y t d s i k m n : ℕ}

open Partners
variable {u b z r : ℕ}

theorem head_select (z : ℕ) :
    ∃ K, ∀ y > 0, ∀ n ≥ K, ∃ i ≤ K, ∃ b,
      2^(n-i)*y / 3^b = z := by
  obtain ⟨J,f⟩ := Itinerary.bounded_head z
  obtain ⟨N,h⟩ := f 0
  refine ⟨J+N,fun y p n a => ?_⟩
  have l : N ≤ 2^n*y := (show N ≤ n by omega).trans
    (Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ p))
  obtain ⟨i,v,b,_,e⟩ := h _ l
  have q : 2^n*y = 2^i*(2^(n-i)*y) := by
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le (by omega : i ≤ n)]
  rw [Tally.path,q,(halves _ _).1] at e
  exact ⟨i,by omega,b,e⟩

theorem split_bounds (h : Path u d x y) :
    2^u*y < 3^d*x+2^u*3^d ∧ 3^d*x < 2^u*y+2^u*3^d := by
  have e := (shortcut_digit_split u x).2.2
  rw [h.1,h.2] at e
  constructor
  · have a := Nat.mul_lt_mul_of_pos_left
      (Nat.lt_div_mul_add (a:=y) (by positivity : 0 < 3^d)) (by positivity : 0 < 2^u)
    rw [← e] at a
    have g := Nat.mul_le_mul_right (3^d) (Nat.mul_div_le x (2^u))
    linarith only [a,g]
  have a := Nat.mul_lt_mul_of_pos_left
    (Nat.lt_div_mul_add (a:=x) (by positivity : 0 < 2^u)) (by positivity : 0 < 3^d)
  rw [e] at a
  have g := Nat.mul_le_mul_right (2^u) (Nat.mul_div_le y (3^d))
  linarith only [a,g]

theorem preserve (h : Path u d x y) (a : 2^u*y/3^b = 3*z+1)
    (l : 2^u*3^d ≤ 3^b) :
    x / 3^(b-d+1) = z := by
  have g : d ≤ b := (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp
    ((Nat.le_mul_of_pos_left _ (by positivity)).trans l)
  have v := (Nat.le_div_iff_mul_le (by positivity : 0 < 3^b)).mp a.ge
  have w := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 3^b)).mp (Nat.lt_succ_of_le a.le)
  obtain ⟨p,q⟩ := split_bounds h
  have f (r : ℕ) : 3^d*(r*3^(b-d+1))=3*r*3^b := by
    rw [mul_left_comm,← pow_add,← Nat.add_assoc,Nat.add_sub_of_le g,pow_succ]
    ring
  apply Nat.div_eq_of_lt_le
  · apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 3^d)
    rw [f]
    linarith only [v,l,p]
  apply Nat.lt_of_mul_lt_mul_left (a:=3^d)
  rw [f]
  linarith only [w,l,q]

theorem room (p : 0 < y) (a : 2^t*y / 3^b = 3*z+1)
    (l : u+2*d+(3*z+2) ≤ t) : 2^u*3^d ≤ 3^b := by
  have w := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 3^b)).mp (Nat.lt_succ_of_le a.le)
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 3*z+2)
  apply le_trans _ w.le
  calc
    _ ≤ 2^(3*z+2)*(2^u*(2^2)^d) := Nat.mul_le_mul Nat.lt_two_pow_self.le
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))
    _ = 2^(u+2*d+(3*z+2)) := by
      rw [← pow_mul,← pow_add,← pow_add,Nat.add_comm (3*z+2)]
    _ ≤ 2^t*y := (Nat.pow_le_pow_right (by decide) l).trans (Nat.le_mul_of_pos_right _ p)

end
end ConjectureLab.Collatz.LeadTrit
