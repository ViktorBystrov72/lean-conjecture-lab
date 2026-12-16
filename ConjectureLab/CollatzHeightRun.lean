module

public import ConjectureLab.CollatzReturnTimes
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Odd inputs and their division times

The sequence Y lists successive odd inputs. T counts all the halvings
before each one. A positive orbit may be periodic. Distinctness on a
short interval follows from the high floor, not from an escape assumption.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns

open Finset

variable {Y T Z U : ℕ → ℕ} {x y g i j n : ℕ}

structure Run (Y T : ℕ → ℕ) : Prop where
  zero : T 0 = 0
  odd : ∀ i, Y i % 2 = 1
  inc : StrictMono T
  edge : ∀ i, 3*Y i+1 = 2^(T (i+1)-T i)*Y (i+1)

theorem run_exists (odd : x % 2 = 1) :
    ∃ Y T : ℕ → ℕ, Run Y T ∧ Y 0 = x := by
  have next (y : ℕ) : ∃ g z : ℕ, ¬2 ∣ z ∧ 3*y+1 = 2^g*z :=
    Nat.exists_eq_pow_mul_and_not_dvd (show 3*y+1 ≠ 0 by omega) 2 (by decide)
  choose G F o e using next
  let Y := fun i => orbit F i x
  let T := fun i => ∑ j ∈ range i, G (Y j)
  have s (i : ℕ) : Y (i+1) = F (Y i) := by
    unfold Y
    induction i generalizing x with
    | zero => rfl
    | succ i ih => exact ih (x:=F x) (by have := o x; omega)
  have u (i : ℕ) : Y i % 2 = 1 := by
    cases i with
    | zero => exact odd
    | succ i => rw [s]; have := o (Y i); omega
  have v (i : ℕ) : T (i+1) = T i + G (Y i) := sum_range_succ _ i
  have h (i : ℕ) : 0 < G (Y i) := by
    by_contra! a
    have b := e (Y i)
    have := o (Y i)
    rw [Nat.eq_zero_of_le_zero a,pow_zero,one_mul] at b
    have := u i
    omega
  refine ⟨Y,T,⟨by simp [T],u,strictMono_nat_of_lt_succ fun i => ?_,fun i => ?_⟩,rfl⟩
  · rw [v]; exact Nat.lt_add_of_pos_right (h i)
  rw [v,Nat.add_sub_cancel_left,s]
  exact e _

theorem Run.shift (r : Run Y T) (s : ℕ) :
    Run (fun i => Y (s+i)) (fun i => T (s+i)-T s) := by
  refine ⟨by simp,fun i => r.odd _,?_,?_⟩
  · intro i j h
    have a := r.inc (Nat.add_lt_add_left h s)
    have b := r.inc.monotone (Nat.le_add_right s i)
    dsimp only
    omega
  intro i
  have a := r.inc.monotone (Nat.le_add_right s i)
  rw [← Nat.add_assoc,show T (s+i+1)-T s-(T (s+i)-T s) = T (s+i+1)-T (s+i) by omega]
  exact r.edge _

private theorem halves_run (g y : ℕ) :
    orbit step g (2^g*y) = y ∧ counts g (2^g*y) = (g,0) := by
  induction g with
  | zero => simp [orbit,counts]
  | succ g ih =>
    rw [pow_succ',Nat.mul_assoc,orbit,counts,show step (2*(2^g*y))=2^g*y by simp [step],
      ih.1,ih.2]
    simp

theorem counts_join (i j x : ℕ) :
    counts (i+j) x =
      ((counts i x).1+(counts j (orbit step i x)).1,
       (counts i x).2+(counts j (orbit step i x)).2) := by
  induction i generalizing x with
  | zero => simp [counts,orbit]
  | succ i ih =>
    rw [Nat.succ_add,counts,counts,orbit,ih]
    split <;> simp [Nat.add_right_comm]

theorem Run.follow (r : Run Y T) (i : ℕ) :
    orbit step (T i+i) (Y 0) = Y i ∧ counts (T i+i) (Y 0) = (T i,i) := by
  induction i with
  | zero => simp [r.zero,orbit,counts]
  | succ i ih =>
    have b : T i < T (i+1) := r.inc (Nat.lt_succ_self i)
    let g := T (i+1)-T i
    have a : T (i+1)+(i+1) = T i+i+(g+1) := by unfold g; omega
    have e : step (Y i) = 2^g*Y (i+1) := by rw [step,ite_eq_right (by rw [r.odd]; decide)]; exact r.edge i
    rw [a,counts_join,travel,ih.1,ih.2,orbit,counts,e,(halves_run _ _).1,
      (halves_run _ _).2,r.odd]
    simp [g,Nat.add_sub_of_le b.le]

/-- This many odd inputs are pairwise distinct on a high orbit. -/
theorem Run.separated (r : Run Y T) (h : ∀ k, 2^71 ≤ orbit step k (Y 0))
    (s : i < j) (l : j < i+72057431991) : Y i ≠ Y j := by
  intro same
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le s.le
  have z := (r.shift i).follow q
  simp only [add_zero] at z
  have a : High (2^71) (Y i) (T (i+q)-T i+q) := by
    intro k _
    rw [← (r.follow i).1,← travel]
    exact h _
  have v := z.1.trans same.symm
  obtain ⟨u,w,b,c,_,p⟩ := a.coordinates (by omega) z.2 (by rw [v]; omega) (by rw [v]; omega)
  omega

/-- The first 93 odd transitions have a uniformly small relative error. -/
theorem Run.window (r : Run Y T) (l : n ≤ 93)
    (h : ∀ i ≤ n, 2^71 ≤ Y i) :
    3^n*Y 0 ≤ 2^(T n)*Y n ∧
    10^15*2^(T n)*Y n ≤ (10^15+n)*3^n*Y 0 := by
  induction n with
  | zero => simp [r.zero]
  | succ n ih =>
    obtain ⟨a,b⟩ := ih (by omega) (fun i hi => h i (by omega))
    have s := r.inc (Nat.lt_succ_self n)
    have e : 2^(T (n+1))*Y (n+1) = 2^(T n)*(3*Y n+1) := by
      rw [r.edge n,← mul_assoc,← pow_add,Nat.add_sub_of_le s.le]
    have f : 10^15+n ≤ 3*Y n := by have := h n (by omega); omega
    rw [mul_assoc (10^15) (2^(T (n+1))),e,pow_succ]
    constructor
    · linarith only [a, Nat.zero_le (2^(T n))]
    have w := Nat.mul_le_mul_left (2^(T n)) f
    have q := Nat.mul_le_mul_left 3 b
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 10^15+n)
    linarith only [Nat.mul_le_mul_left (10^15+n+1) q,Nat.mul_le_mul_left (10^15) w]

end ConjectureLab.Collatz.Returns
