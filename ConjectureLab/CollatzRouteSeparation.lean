module

public import ConjectureLab.CollatzRouteZeros
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separating possible stopping times by the order of three modulo powers of two
-/

@[expose] public section
namespace ConjectureLab.Collatz.Route

open Finset
open scoped Classical

noncomputable section

variable {b n m h k i j x y p t : ℕ} {a : Bool} {w v : List Bool}

open Fusion (bits delay order_two)

theorem delay_bound (g : 0 < i) (h : i ≤ 3*k) : delay i ≤ readout k := by
  have v : 2^bits i ≤ i := Nat.le_of_dvd g (Nat.ordProj_dvd _ _)
  have r : 2^bits i < 2^(k.log2+1+2) := by
    rw [pow_add _ _ 2]
    have p := Nat.lt_log2_self (n := k)
    omega
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp r
  unfold delay readout
  split <;> omega

theorem cancel_unit {z u : ℤ} (k : ¬ (2:ℤ) ∣ u)
    (e : (2:ℤ)^p ∣ u*z) : (2:ℤ)^p ∣ z := by
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_pow,Int.natAbs_mul] at e
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_pow]
  have h : Nat.Coprime 2 u.natAbs :=
    Nat.prime_two.coprime_iff_not_dvd.mpr (by simpa using mt Int.natCast_dvd.mpr k)
  exact (h.pow_left p).dvd_of_dvd_mul_left e

theorem separate (g : x ∈ active b n) (q : i < j) (l : j ≤ height n x)
    (e : (27:ℤ)^i * rep n x ≡ 27^j * rep n x [ZMOD 2^p]) :
    p ≤ height n x + readout (height n x) := by
  let d := 3*(j-i)
  have s : 0 < d := by unfold d; omega
  obtain ⟨u,r,h⟩ := order_two s
  have v : (27:ℤ)^j = 27^i * (1 + 2^delay d * u) := by
    have t : (3:ℤ)^d = 1+2^delay d * u := by exact_mod_cast h
    rw [← t,show (3:ℤ)^d = 27^(j-i) by unfold d; rw [pow_mul]; norm_num,
      ← pow_add,Nat.add_sub_of_le q.le]
  have a := Int.modEq_iff_dvd.mp e
  rw [show (27:ℤ)^j * rep n x - 27^i * rep n x =
      27^i * ((u:ℤ)*(2^delay d * rep n x)) by rw [v]; ring] at a
  have z := cancel_unit (u := u) (by exact_mod_cast r) (cancel_odd a)
  have h₁ := delay_bound s (by unfold d; omega : d ≤ 3*height n x)
  by_cases f : delay d ≤ p
  · have t : (2:ℤ)^(p-delay d) ∣ rep n x := by
      apply (mul_dvd_mul_iff_left (by positivity : (2:ℤ)^delay d ≠ 0)).mp
      rwa [← pow_add,Nat.add_sub_of_le f]
    have := height_max g _ t
    omega
  omega

/-- At fixed unspent valuation, a short list of subsequent
carries distinguishes all possible lengths of a zero run. -/
theorem distinguish (g : x ∈ active b n) (l : i ≤ height n x) (r : j ≤ height n x)
    (hi : i+w.length ≤ n) (hj : j+w.length ≤ n)
    (t : w.length = readout (height n x)) (s : height n x < p+164)
    (u : (2:ℤ)^p * rep (n-i) k = rep n x)
    (v : (2:ℤ)^p * rep (n-j) y = rep n x)
    (same : digits (n-i) k w = digits (n-j) y w) : i = j := by
  have m : (27:ℤ)^i * 27^(n-i) = 27^j * 27^(n-j) := by
    rw [← pow_add,← pow_add,Nat.add_sub_of_le (by omega),Nat.add_sub_of_le (by omega)]
  have f := congruent (by omega) (by omega) same m
  have a := f.mul_left' (c := (2:ℤ)^p)
  rw [mul_left_comm _ ((27:ℤ)^i),mul_left_comm _ ((27:ℤ)^j),u,v,← pow_add] at a
  have := (width_bounds w).1
  have := readout_min (height n x)
  rcases lt_trichotomy i j with e|e|e
  · have := separate g e r a
    omega
  · exact e
  have := separate g e l a.symm
  omega

end
end ConjectureLab.Collatz.Route
