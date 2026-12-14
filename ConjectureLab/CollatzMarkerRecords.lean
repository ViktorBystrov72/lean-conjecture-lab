module

public import ConjectureLab.CollatzMarkerThreshold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Strict upper records for powers of two over powers of three

An upper record minimizes the multiplicative excess over one among
all smaller positive binary exponents. The smooth prefix lemma supplies
arbitrarily close records without logarithms or a search bound.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Markers
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier

variable {n m x p u q v : ℕ}

structure Record (p u : ℕ) : Prop where
  gap : 3^u < 2^p
  best : ∀ q < p, ∀ v, 3^v < 2^q → 2^p*3^v < 2^q*3^u

theorem near_exists (n : ℕ) : ∃ p u, Near n p u := by
  let a := 6*n
  obtain ⟨B,h⟩ := smooth_prefix (2^a+1) (Nat.succ_pos _)
  obtain ⟨i,u,e⟩ := h (2^B) Nat.lt_two_pow_self.le
  have pos : 0 < 2^i*3^u := by positivity
  have low : (2^a+1)*(2^i*3^u) ≤ 2^B := by rw [← e]; exact Nat.div_mul_le_self _ _
  have hi : 2^B < (2^a+1+1)*(2^i*3^u) :=
    (Nat.div_lt_iff_lt_mul pos).mp (by omega)
  have lt : 2^(i+a)*3^u < 2^B := by rw [pow_add]; nlinarith only [pos,low]
  have small : i+a ≤ B := by
    by_contra! bad
    have z := Nat.pow_le_pow_right (by decide : 0 < 2) bad.le
    have := Nat.le_mul_of_pos_right (2^(i+a)) (show 0 < 3^u by positivity)
    omega
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le small
  rw [pow_add 2 (i+a)] at lt hi
  refine ⟨p,u,Nat.lt_of_mul_lt_mul_left lt,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (i+a))
  have aa : 6*n ≤ 2^a := Nat.lt_two_pow_self.le
  have b := Nat.mul_le_mul_right (2^i*3^u) aa
  have c := Nat.mul_le_mul_left (3*n) hi.le
  rw [pow_add] at c ⊢
  nlinarith only [b,c]

theorem record_near (n : ℕ) : ∃ p u, Record p u ∧ Near n p u := by
  classical
  let p := Nat.find (near_exists n)
  obtain ⟨u,h⟩ : ∃ u, Near n p u := Nat.find_spec (near_exists n)
  refine ⟨p,u,⟨h.1,?_⟩,h⟩
  intro q lt v lo
  by_contra! bad
  apply Nat.find_min (near_exists n) lt
  refine ⟨v,lo,?_⟩
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 3^u by positivity)
  have a := Nat.mul_le_mul_left (3*n) bad
  have b := Nat.mul_le_mul_right (3^v) h.2
  nlinarith only [a,b]

theorem Near.large (h : Near n p u) : 3*n ≤ 3^u := by
  have b := Nat.mul_le_mul_left (3*n) (show 3^u+1 ≤ 2^p from h.1)
  nlinarith only [b,h.2]

theorem Near.deep (h : Near n p u) (size : 3^m ≤ n) : m < u := by
  by_contra! le
  have pos : 0 < 3^m := by positivity
  have := Nat.pow_le_pow_right (by decide : 0 < 3) le
  have := h.large
  omega

theorem Record.shorter (r : Record p u) (lt : q < p) (lo : 3^v < 2^q) : v < u := by
  by_contra! bad
  have h := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) lt.le)
    (Nat.pow_le_pow_right (by decide : 0 < 3) bad)
  exact not_lt_of_ge h (r.best q lt v lo)

theorem Record.dominate (r : Record p u) (lt : q < p) (lo : 3^v < 2^q) :
    2^p < 2^q * 3^(u-v) := by
  apply Nat.lt_of_mul_lt_mul_right (a := 3^v)
  rw [Nat.mul_assoc (2^q),← pow_add,Nat.sub_add_cancel (r.shorter lt lo).le]
  exact r.best q lt v lo

theorem Record.nested (r : Record p u) (lt : q < p) (lo : 3^v < 2^q)
    (h : Over q v x) : Over p u x := by
  unfold Over at *
  calc
    _ ≤ (2^q*3^(u-v))*x := Nat.mul_le_mul_right _ (r.dominate lt lo).le
    _ = 3^(u-v)*(2^q*x) := by ring
    _ ≤ 3^(u-v)*orbit grow v x := Nat.mul_le_mul_left _ h
    _ ≤ orbit grow (u-v) (orbit grow v x) := grow_lower _ _
    _ = _ := by rw [← grow_add,Nat.add_sub_of_le (r.shorter lt lo).le]

theorem Last.excludes (h : Last p u x) (r : Record p u) (lt : q < p)
    (lo : 3^v < 2^q) (i : ℕ) (hi : 0 < i) :
    orbit grow v (orbit shortcut i x) < 2^q*orbit shortcut i x :=
  lt_of_not_ge (fun a => h.after i hi (r.nested lt lo a))


end
end Markers
end ConjectureLab.Collatz
