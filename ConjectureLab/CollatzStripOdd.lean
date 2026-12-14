module

public import ConjectureLab.CollatzStripLevel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Moving the cut past an odd input

The power of two in the correction divides the numerator of the
fractional return. An odd predecessor always stays in the strip.
Forward motion can leave it only across the lower endpoint.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace PrefixForest
open Finset

noncomputable section

open Choices Partners Savings Frontier Markers Separation Tally

variable {p u x y z k a b r s t : ℕ}

theorem odd_double (o : x%2=1) : 2*shortcut x = 3*x+1 := by
  simp [shortcut,o]
  omega

theorem odd_formula (o : x%2=1) (f : Read u x k y) :
    2 * orbit grow u (shortcut x) = 3 * orbit grow u x + 2^k ∧
    2^k ∣ orbit grow u (shortcut x) := by
  have e : 2 * orbit grow u (shortcut x) = 2^k * (3*y+1) := by
    rw [← double_image,odd_double o,← grow_odd o,← grow_commute,f.1]
    change orbit grow 1 _ = _
    rw [grow_scale]
    change 2^k * grow y = _
    rw [grow_odd (by have := f.2; omega : y%2=1)]
  refine ⟨by rw [e,f.1]; ring,?_⟩
  obtain ⟨a,b⟩ : 2 ∣ 3*y+1 := by have := f.2; omega
  rw [b,Nat.mul_left_comm] at e
  exact ⟨a,Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) e⟩

theorem odd_balance (p : ℕ) (o : x%2=1) (f : Read u x k y) :
    2 * orbit grow u (shortcut x) + 3 * (2^p*x) + 2^p =
      3 * orbit grow u x + 2^k + 2 * (2^p*shortcut x) := by
  rw [(odd_formula o f).1]
  have e := congrArg (fun i => 2^p*i) (odd_double o)
  nlinarith only [e]

theorem Strip.back_odd (h : Strip p u (shortcut x)) (o : x%2=1) : Strip p u x := by
  obtain ⟨k,y,f⟩ := read_exists (show 0<x by omega) u
  have lt : k < p := by
    by_contra! le
    exact h.not_dvd (dvd_trans (Nat.pow_dvd_pow 2 le) (odd_formula o f).2)
  have sm := Nat.pow_lt_pow_right (by decide : 1 < 2) lt
  have e := odd_balance p o f
  have eq := h.eq
  have b := h.bounds
  unfold Strip
  rw [mul_add,mul_one]
  constructor <;> nlinarith only [sm,e,eq,b.1,b.2,Nat.zero_le (2^k)]

theorem Strip.digit (h : Strip p u x) (f : Read u x k y) :
    2^k ∣ excess p u x ∧ 2^k ∣ 2^p := by
  have dv := Nat.pow_dvd_pow 2 (h.shorter f).le
  refine ⟨?_,dv⟩
  rw [excess,f.1]
  exact Nat.dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left dv _)

theorem Strip.small_digit (h : Strip p u x) (f : Read u x k y) :
    2^k ≤ excess p u x ∧ 2^k + excess p u x ≤ 2^p := by
  obtain ⟨e,d⟩ := h.digit f
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt h.bounds.2) (Nat.dvd_sub d e)
  exact ⟨Nat.le_of_dvd h.bounds.1 e,by have := h.bounds.2; omega⟩

theorem Strip.odd_step (h : Strip p u x) (o : x%2=1) (f : Read u x k y) :
    2 * orbit grow u (shortcut x) + 2^p =
      2 * (2^p*shortcut x) + 3 * excess p u x + 2^k := by
  have := odd_balance p o f
  rw [h.eq] at this
  omega

theorem Strip.odd_cap (h : Strip p u x) (o : x%2=1) :
    orbit grow u (shortcut x) < 2^p * (shortcut x+1) := by
  obtain ⟨k,y,f⟩ := read_exists h.pos u
  have e := h.odd_step o f
  have b := h.small_digit f
  have c := h.bounds
  rw [mul_add,mul_one]
  omega

theorem Strip.odd_mono (h : Strip p u x) (o : x%2=1) :
    excess p u (shortcut x) ≤ excess p u x := by
  obtain ⟨k,y,f⟩ := read_exists h.pos u
  have e := h.odd_step o f
  have b := h.small_digit f
  unfold excess at *
  omega

end
end PrefixForest
end ConjectureLab.Collatz
