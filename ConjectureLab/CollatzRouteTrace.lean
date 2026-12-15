module

public import ConjectureLab.CollatzRouteCarry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A carry sequence determines the starting frequency at sufficient length
-/

@[expose] public section
namespace ConjectureLab.Collatz.Route

open Finset
open scoped Classical

noncomputable section

variable {b n m h k i j x y p t : ℕ} {a : Bool} {w v : List Bool}

def width : List Bool → ℕ
  | [] => 0
  | c :: v => span c + width v

def ancestor (n x : ℕ) : List Bool → ℕ
  | [] => x
  | c :: v => ancestor (n-1) (parent n x c) v

def digits (n x : ℕ) : List Bool → List ℤ
  | [] => []
  | c :: v => carry n x c :: digits (n-1) (parent n x c) v

theorem width_bounds (w : List Bool) :
    162*w.length ≤ width w ∧ width w ≤ 164*w.length := by
  induction w with
  | nil => simp [width]
  | cons c w ih =>
    rw [width,List.length_cons]
    have := span_lo c
    have := span_hi c
    omega

theorem width_append (w v : List Bool) : width (w++v) = width w+width v := by
  induction w <;> simp_all [width,add_assoc]

theorem ancestor_append (n x : ℕ) (w v : List Bool) :
    ancestor n x (w++v) = ancestor (n-w.length) (ancestor n x w) v := by
  induction w generalizing n x with
  | nil => simp [ancestor]
  | cons c w ih =>
    simp only [List.cons_append,ancestor,List.length_cons,ih,
      show n-1-w.length=n-(w.length+1) by omega]

theorem digits_append (n x : ℕ) (w v : List Bool) :
    digits n x (w++v) = digits n x w ++ digits (n-w.length) (ancestor n x w) v := by
  induction w generalizing n x with
  | nil => simp [digits,ancestor]
  | cons c w ih =>
    simp only [List.cons_append,digits,ancestor,List.length_cons,ih,
      show n-1-w.length=n-(w.length+1) by omega]

theorem digits_length (n x : ℕ) (w : List Bool) : (digits n x w).length = w.length := by
  induction w generalizing n x <;> simp_all [digits]

theorem digits_mem (l : w.length ≤ n) (x : ℕ) :
    ∀ e ∈ digits n x w, e ∈ alphabet := by
  induction w generalizing n x with
  | nil => simp [digits]
  | cons c w ih =>
    rw [List.length_cons] at l
    rw [digits,List.forall_mem_cons]
    exact ⟨carry_mem (by omega) _ _,ih (by omega) _⟩

theorem ancestor_active (l : b+w.length ≤ n) (g : x ∈ active b n) :
    ancestor n x w ∈ active b (n-w.length) := by
  induction w generalizing n x with
  | nil => simpa [ancestor]
  | cons c w ih =>
    rw [List.length_cons] at l
    rw [ancestor,List.length_cons,show n-(w.length+1)=n-1-w.length by omega]
    exact ih (by omega) (parent_active (by omega) g c)

/-- The same carries at possibly different precisions.
The multipliers put the two frequencies over one denominator. -/
theorem congruent (l : w.length ≤ n) (k : w.length ≤ m)
    (e : digits n x w = digits m y w)
    {A B : ℤ} (h : A*27^n = B*27^m) :
    A*rep n x ≡ B*rep m y [ZMOD 2^width w] := by
  induction w generalizing n m x y with
  | nil => simp [width,Int.ModEq]
  | cons c w ih =>
    simp only [List.length_cons] at l k
    simp only [digits,List.cons.injEq] at e
    have u : A*27^(n-1) = B*27^(m-1) := by
      apply mul_right_cancel₀ (show (27:ℤ) ≠ 0 by decide)
      rwa [mul_assoc,mul_assoc,← pow_succ,← pow_succ,
        Nat.sub_add_cancel (by omega),Nat.sub_add_cancel (by omega)]
    have v := ih (by omega) (by omega) e.2 u
    have z := v.mul_left' (c := (2:ℤ)^span c)
    rw [mul_left_comm _ A,mul_left_comm _ B,carry_eq,carry_eq,
      mul_add A,mul_add B,← mul_assoc A,← mul_assoc B,u,e.1,
      ← pow_add,← width] at z
    exact Int.ModEq.add_right_cancel' _ z

theorem recover (l : w.length ≤ n) (h : 5*n ≤ width w)
    (u : x < 27^n) (v : y < 27^n) (e : digits n x w = digits n y w) : x=y := by
  have a := congruent l l e (A := 1) (B := 1) rfl
  rw [one_mul,one_mul,Int.modEq_iff_dvd] at a
  have b : (27:ℤ)^n ≤ 2^width w := by
    apply le_trans _ (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) h)
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have q := rep_bounds n x
  have r := rep_bounds n y
  exact rep_inj u v (sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd a (by rw [abs_lt]; omega))).symm

end
end ConjectureLab.Collatz.Route
