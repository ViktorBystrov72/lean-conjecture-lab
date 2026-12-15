module

public import ConjectureLab.CollatzCountDelay
public import ConjectureLab.CollatzMixingWitnesses
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reading a Fourier frequency at successive ternary precisions

At height h a frequency is indexed modulo 27^h. Deleting the
last packet divides the index by a power of two modulo 27^(h-1).
The carry is defined using the centered representatives.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Route

open Finset
open scoped Classical

noncomputable section

variable {b n m h k i j x y p t : ℕ} {a : Bool} {w v : List Bool}

def span (a : Bool) : ℕ := if a then 164 else 162

theorem span_lo (a : Bool) : 162 ≤ span a := by cases a <;> decide
theorem span_hi (a : Bool) : span a ≤ 164 := by cases a <;> decide

def active (b n : ℕ) : Finset ℕ :=
  (range (27^n)).filter (fun x => ¬27^b ∣ x)

theorem mem_active : x ∈ active b n ↔ x < 27^n ∧ ¬27^b ∣ x := by
  simp [active]

def rep (n x : ℕ) : ℤ := (x : ℤ).bmod (27^n)

theorem rep_eq (n x : ℕ) : rep n x ≡ x [ZMOD (27:ℤ)^n] := by
  have e : rep n x ≡ x [ZMOD ((27^n:ℕ):ℤ)] := Int.bmod_emod
  push_cast at e
  exact e

theorem rep_bounds (n x : ℕ) : -(27:ℤ)^n ≤ 2*rep n x ∧ 2*rep n x < (27:ℤ)^n := by
  have g := Int.le_bmod (x := (x:ℤ)) (by positivity : 0 < (27:ℕ)^n)
  have e := Int.bmod_lt (x := (x:ℤ)) (by positivity : 0 < (27:ℕ)^n)
  rw [Nat.cast_pow,Nat.cast_ofNat] at g e
  unfold rep
  omega

theorem rep_inj (hx : x < 27^n) (hy : y < 27^n) (e : rep n x = rep n y) : x = y := by
  have a := rep_eq n x
  rw [e] at a
  have h : (x:ℤ) ≡ y [ZMOD ((27^n:ℕ):ℤ)] := by
    push_cast
    exact a.symm.trans (rep_eq _ _)
  exact (Int.natCast_modEq_iff.mp h).eq_of_lt_of_lt hx hy

theorem rep_ne (g : x ∈ active b n) : rep n x ≠ 0 := by
  intro h
  have u : rep n x = rep n 0 := by rw [h]; simp [rep]
  have e := rep_inj (mem_active.mp g).1 (by positivity) u
  exact (mem_active.mp g).2 (by rw [e]; exact dvd_zero _)

theorem cop (n p : ℕ) : (27^n).Coprime (2^p) :=
  ((show Nat.Coprime 27 2 by decide).pow_left n).pow_right p

theorem inverse_exists (n p : ℕ) : ∃ z, 2^p*z ≡ 1 [MOD 27^n] := by
  have q := Routing.mod_solve (3*n) (2^p) 0 (Routing.pow32 _ _) 1
  rw [pow_mul,show (3:ℕ)^3 = 27 by decide] at q
  obtain ⟨z,_,e⟩ := q
  exact ⟨z,by simpa using e⟩

def parent (n x : ℕ) (a : Bool) :=
  (x * Nat.find (inverse_exists (n-1) (span a))) % 27^(n-1)

theorem parent_lt (n x : ℕ) (a : Bool) : parent n x a < 27^(n-1) :=
  Nat.mod_lt _ (by positivity)

theorem parent_eq (n x : ℕ) (a : Bool) :
    2^span a * parent n x a ≡ x [MOD 27^(n-1)] := by
  unfold parent
  apply ((Nat.mod_modEq _ _).mul_left _).trans
  rw [mul_left_comm]
  simpa only [mul_one] using (Nat.find_spec (inverse_exists (n-1) (span a))).mul_left x

theorem parent_active (l : b < n) (g : x ∈ active b n) (a : Bool) :
    parent n x a ∈ active b (n-1) := by
  refine mem_active.mpr ⟨parent_lt _ _ _,fun h => ?_⟩
  exact (mem_active.mp g).2
    (((parent_eq n x a).dvd_iff (pow_dvd_pow 27 (by omega : b ≤ n-1))).mp
      (dvd_mul_of_dvd_right h _))

def carry (n x : ℕ) (a : Bool) : ℤ :=
  (2^span a*rep (n-1) (parent n x a) - rep n x) / 27^(n-1)

theorem carry_eq (n x : ℕ) (a : Bool) :
    2^span a*rep (n-1) (parent n x a) = rep n x + 27^(n-1)*carry n x a := by
  have g := Int.natCast_modEq_iff.mpr (parent_eq n x a)
  push_cast at g
  have l : n-1 ≤ n := by omega
  have e := ((rep_eq n x).of_dvd (pow_dvd_pow (27:ℤ) l)).trans
    (g.symm.trans ((rep_eq (n-1) _).mul_left _).symm)
  rw [carry,Int.mul_ediv_cancel' (Int.modEq_iff_dvd.mp e)]
  ring

end
end ConjectureLab.Collatz.Route
