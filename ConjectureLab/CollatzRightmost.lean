module

public import ConjectureLab.CollatzPartnerGrowth
public import ConjectureLab.CollatzInverseClock
public import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith

/-!
# Uniform error for the largest start with a given image

At a highly divisible target the inverse cover supplies a start near
the affine upper bound. A target with fewer trailing zeroes can use the
previous iterate, since the last increment is small. No bound on the
number of bits of the original integer is needed.
-/


@[expose] public section
namespace ConjectureLab.Collatz
namespace Partners
open Finset

open Cover

variable {d n y k : ℕ}

def rightmost (d n : ℕ) : ℕ :=
  Nat.findGreatest (fun x => orbit grow d x = orbit grow d n) (orbit grow d n / 3^d)

private theorem below (eq : orbit grow d y = orbit grow d n) :
    y ≤ orbit grow d n / 3^d := by
  rw [← eq,Nat.le_div_iff_mul_le (Nat.pow_pos (by decide)),mul_comm]
  exact grow_lower y d

theorem rightmost_eq (d n : ℕ) :
    orbit grow d (rightmost d n) = orbit grow d n := by
  exact Nat.findGreatest_spec (P := fun x => orbit grow d x = orbit grow d n)
    (below (y := n) (d := d) rfl) rfl

theorem le_rightmost (eq : orbit grow d y = orbit grow d n) :
    y ≤ rightmost d n := Nat.le_findGreatest (below eq) eq

theorem rightmost_next (d n : ℕ) : rightmost d n ≤ rightmost (d+1) n := by
  apply le_rightmost
  rw [grow_add,grow_add d 1 n,rightmost_eq]

theorem rightmost_double (d n : ℕ) :
    2*rightmost d n ≤ rightmost d (2*n) := by
  apply le_rightmost
  have eq (m : ℕ) : orbit grow d (2*m) = 2*orbit grow d m := by
    simpa using grow_scale d 1 m
  rw [eq,eq n,rightmost_eq]

private theorem last_bit (pos : 0 < n) (small : ¬2^k ∣ grow n) :
    2*grow n ≤ 6*n + 2^k := by
  obtain ⟨i,x,u,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd pos.ne' 2 (by decide)
  have eq : grow (2^i*x) = 2^i*(3*x+1) := by
    have h := grow_scale 1 i x
    change grow _ = 2^i*grow x at h
    rwa [grow_odd (by omega : x%2 = 1)] at h
  have lt : i < k := by
    by_contra! ge
    rw [eq] at small
    exact small (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 ge) _)
  have bound := Nat.pow_le_pow_right (by decide : 0 < 2) (show i+1 ≤ k from lt)
  rw [pow_succ] at bound
  rw [eq]
  linarith only [bound]

private theorem unit_image (pos : 0 < n) (d : ℕ) : ¬3 ∣ orbit grow (d+1) n := by
  obtain ⟨t,c⟩ := odd_clock pos (d+1)
  rw [← c,restore]
  intro h
  rcases Nat.prime_three.dvd_mul.mp h with a | a
  · have := Nat.prime_three.dvd_of_dvd_pow a
    omega
  · exact unit_target (by omega : 0 < oddSteps t n) a

private theorem highly_divisible (u : ¬3 ∣ orbit grow d n)
    (div : 2^clock d ∣ orbit grow d n) :
    orbit grow d n ≤ 3^d*rightmost d n + 2*2^clock d := by
  obtain ⟨v,hv⟩ := div
  have unit : ¬3 ∣ v := fun a => u (hv.symm ▸ (dvd_mul_of_dvd_right a (2^clock d)))
  obtain ⟨z,_,p,err⟩ := invert d unit
  have eq : orbit grow d z = orbit grow d n := by
    calc
      _ = 2^clock d*orbit shortcut (clock d) z := by
        simpa only [p.2] using restore (clock d) z
      _ = _ := by rw [p.1,hv]
  rw [hv]
  exact err.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (le_rightmost eq)) _)

/-- For every start and every depth, the error in the affine numerator
is at most sixteen times 2 raised to the integer part of 5d/2. -/
theorem uniform_error (pos : 0 < n) (d : ℕ) :
    3^d*rightmost d n ≤ orbit grow d n ∧
    orbit grow d n ≤ 3^d*rightmost d n + 2*2^clock d := by
  refine ⟨by simpa only [rightmost_eq] using grow_lower (rightmost d n) d,?_⟩
  induction d with
  | zero =>
    have h := le_rightmost (n := n) (d := 0) rfl
    rw [orbit,pow_zero,one_mul]
    omega
  | succ d ih =>
    by_cases div : 2^clock (d+1) ∣ orbit grow (d+1) n
    · exact highly_divisible (unit_image pos d) div
    have step : orbit grow (d+1) n = grow (orbit grow d n) := grow_add d 1 n
    rw [step] at div ⊢
    have prev := (Nat.mul_pos (Nat.pow_pos (by decide)) pos).trans_le (grow_lower n d)
    have small := last_bit prev div
    have ratio : 2^clock d*4 ≤ 2^clock (d+1) := by
      rw [show 4 = (2:ℕ)^2 by rfl, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by unfold clock; omega)
    have prev_max := Nat.mul_le_mul_left (3^d) (rightmost_next d n)
    rw [pow_succ 3 d]
    linarith only [small,prev_max,ratio,ih]

end Partners
end ConjectureLab.Collatz
