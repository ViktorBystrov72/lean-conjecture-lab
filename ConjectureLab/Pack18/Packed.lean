module

public import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring

/-!
# Parallel integer comparisons inside the kernel

A numeral stores a row of unsigned 128-bit words. A spare top bit in each
word permits testing all inequalities with a single mask. The proofs below
establish the absence of borrows between words. No machine arithmetic or
external evaluator is used to justify the comparisons.
-/
@[expose] public section
namespace ConjectureLab.Pack18.Packed

def base : Nat := 2^128
def flag : Nat := 2^127
def row : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => f 0 + base * row n (fun i => f (i+1))

def ones (n : Nat) := row n (fun _ => 1)
def top (n : Nat) := ones n * flag
def word (x i : Nat) := (x >>> (128*i)) % base

theorem base_pos : 0 < base := by decide

theorem row_ext {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    row n f = row n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [row,row,h 0 (by omega),ih (f:=fun i=>f (i+1)) (g:=fun i=>g (i+1))
      (fun i hi => h (i+1) (by omega))]

theorem row_add (n : Nat) (f g : Nat → Nat) :
    row n f + row n g = row n (fun i => f i + g i) := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [row,row,row,← ih (fun i => f (i+1)) (fun i => g (i+1))]
    ring

theorem row_mul (n : Nat) (f : Nat → Nat) (a : Nat) :
    row n f * a = row n (fun i => f i * a) := by
  induction n generalizing f with
  | zero => exact Nat.zero_mul _
  | succ n ih =>
    rw [row,row,← ih (fun i => f (i+1))]
    ring

theorem constant (n a : Nat) : ones n * a = row n (fun _ => a) := by
  simp only [ones,row_mul,one_mul]

theorem row_sub {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → g i ≤ f i) :
    row n f - row n g = row n (fun i => f i - g i) := by
  have sum : row n (fun i => f i - g i) + row n g = row n f := by
    rw [row_add]
    exact row_ext fun i hi => Nat.sub_add_cancel (h i hi)
  exact Nat.sub_eq_of_eq_add sum.symm

theorem word_succ (x i : Nat) : word x (i+1) = word (x/base) i := by
  simp only [word, Nat.shiftRight_eq_div_pow, Nat.mul_add, Nat.mul_one, base,
    Nat.div_div_eq_div_mul,pow_add]
  rw [Nat.mul_comm (2^128)]

@[simp] theorem word_head (x : Nat) : word x 0 = x % base := by simp [word]

theorem row_word {n : Nat} {f : Nat → Nat} (h : ∀ i, i < n → f i < base)
    {i : Nat} (hi : i < n) : word (row n f) i = f i := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    have h0 := h 0 (by omega)
    rw [row]
    cases i with
    | zero => rw [word_head,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h0]
    | succ k =>
      rw [word_succ,Nat.add_mul_div_left _ _ base_pos, Nat.div_eq_of_lt h0,zero_add]
      exact ih (f:=fun j=>f (j+1)) (fun j hj=>h (j+1) (by omega)) (by omega)

theorem expand {n x : Nat} (h : x < base^n) : x = row n (word x) := by
  induction n generalizing x with
  | zero =>
    simp only [pow_zero] at h
    simp only [row]
    omega
  | succ n ih =>
    rw [pow_succ] at h
    rw [row,word_head]
    have eq : (fun i => word x (i+1)) = word (x/base) := funext (word_succ x)
    rw [eq,← ih ((Nat.div_lt_iff_lt_mul base_pos).mpr h)]
    exact (Nat.mod_add_div x base).symm

theorem bit_word (x i : Nat) : (word x i).testBit 127 = x.testBit (127+128*i) := by
  simp only [word,base,Nat.testBit_mod_two_pow,Nat.shiftRight_eq_div_pow,
    Nat.testBit_div_two_pow,show decide (127<128) = true from by decide,Bool.true_and]

theorem test_sound {n : Nat} {f g : Nat → Nat} (hf : ∀ i, i < n → f i < flag)
    (hg : ∀ i, i < n → g i < flag)
    (pass : ((top n + row n f - row n g) &&& top n) = top n) :
    ∀ i, i < n → g i ≤ f i := by
  have h1 (i : Nat) (hi : i < n) : g i ≤ flag + f i := by
    have := hg i hi
    omega
  have h2 (i : Nat) (hi : i < n) : flag + f i - g i < base := by
    have := hf i hi
    have b : base = 2*flag := by decide
    omega
  have h3 (i : Nat) (_hi : i < n) : flag < base := by decide
  rw [top,constant,row_add,row_sub h1] at pass
  intro i hi
  have bits := congrArg (fun x : Nat => x.testBit (127+128*i)) pass
  rw [Nat.testBit_and,← bit_word,← bit_word,row_word h2 hi,
    row_word (f:=fun _ => flag) h3 hi] at bits
  have bit : flag.testBit 127 = true := Nat.testBit_two_pow_self
  rw [bit,Bool.and_true] at bits
  have low : flag ≤ flag + f i - g i := Nat.ge_two_pow_of_testBit bits
  have : 0 < flag := by decide
  omega

end ConjectureLab.Pack18.Packed
