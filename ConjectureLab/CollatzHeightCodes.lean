module

public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# A finite set of codes for fifty odd values in a narrow interval

An anchor divides the window into a left and a right part. Each coordinate
records a number of divisions relative to the anchor. We count all
coordinate choices, without imposing the compatibility of adjacent ones.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns.Narrow

open Finset

/-- The lower endpoint, inclusive. Distinct odd inputs along the path
are separated in time by at least one division. -/
def lower (a i : ℕ) :=
  if i < a then (3^(a-i) : ℕ).log2 + 1
  else if a < i then (10*3^(i-a)/31 : ℕ).log2 + 1
  else 0

def upper (a i : ℕ) :=
  if i < a then ((10^12+1)*31*3^(a-i)/(10^12*10) : ℕ).log2
  else if a < i then ((10^12+1)*3^(i-a)/10^12 : ℕ).log2
  else 0

def width (a i : ℕ) := upper a i + 1 - lower a i

/-- The first component names an anchor. -/
abbrev Code := Σ a : Fin 50, (i : Fin 50) → Fin (width a i)

private def slots (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => slots a n * width a n

private def total : ℕ → ℕ
  | 0 => 0
  | n+1 => total n + slots n 50

private theorem slots_eq (a n : ℕ) : slots a n = ∏ i ∈ range n, width a i := by
  induction n with
  | zero => simp [slots]
  | succ n ih => rw [slots,ih,prod_range_succ]

private theorem total_eq (n : ℕ) :
    total n = ∑ a ∈ range n, ∏ i ∈ range 50, width a i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,slots_eq,sum_range_succ]

set_option maxRecDepth 4096 in
theorem capacity : Fintype.card Code = 63350767616 := by
  simp only [Code,Fintype.card_sigma,Fintype.card_pi,Fintype.card_fin]
  have e (a : Fin 50) : ∏ i : Fin 50, width a i = ∏ i ∈ range 50, width a i :=
    Fin.prod_univ_eq_prod_range (width a) _
  simp_rw [e]
  rw [Fin.sum_univ_eq_sum_range (fun a => ∏ i ∈ range 50, width a i),← total_eq]
  decide +kernel

variable {g a i : ℕ}

private theorem log_strict {x y : ℕ} (h : (2:ℕ)^x < 2^y) : x < y :=
  lt_of_not_ge fun a => h.not_ge (Nat.pow_le_pow_right (by decide) a)

private theorem left_table : ∀ r : Fin 49,
    let d := r.val+1
    2^((3^d : ℕ).log2) < 3^d ∧
    (10^12+1)*31*3^d < 10^12*10*2^(((10^12+1)*31*3^d/(10^12*10) : ℕ).log2+1) := by
  decide +kernel

private theorem right_table : ∀ r : Fin 49,
    let d := r.val+1
    (31*2^((10*3^d/31 : ℕ).log2) < 10*3^d ∨ (10*3^d/31 : ℕ).log2 = 0) ∧
    (10^12+1)*3^d < 10^12*2^(((10^12+1)*3^d/10^12 : ℕ).log2+1) := by
  decide +kernel

theorem left (u : i < a) (v : a < 50)
    (l : 3^(a-i) ≤ 2^g) (h : 10^12*10*2^g ≤ (10^12+1)*31*3^(a-i)) :
    lower a i ≤ g ∧ g ≤ upper a i := by
  have e := left_table ⟨a-i-1,by omega⟩
  dsimp only at e
  rw [show a-i-1+1 = a-i by omega] at e
  simp only [lower,upper,ite_eq_left u]
  constructor
  · exact log_strict (e.1.trans_le l)
  exact Nat.le_of_lt_succ (log_strict
    (Nat.lt_of_mul_lt_mul_left (h.trans_lt e.2)))

theorem right (u : a < i) (v : i < 50) (p : 0 < g)
    (l : 10*3^(i-a) ≤ 31*2^g) (h : 10^12*2^g ≤ (10^12+1)*3^(i-a)) :
    lower a i ≤ g ∧ g ≤ upper a i := by
  have e := right_table ⟨i-a-1,by omega⟩
  dsimp only at e
  rw [show i-a-1+1 = i-a by omega] at e
  simp only [lower,upper,ite_eq_right (not_lt.mpr u.le),ite_eq_left u]
  constructor
  · rcases e.1 with b|b
    · exact log_strict (Nat.lt_of_mul_lt_mul_left (b.trans_le l))
    rw [b]
    exact p
  exact Nat.le_of_lt_succ (log_strict
    (Nat.lt_of_mul_lt_mul_left (h.trans_lt e.2)))

end ConjectureLab.Collatz.Returns.Narrow
