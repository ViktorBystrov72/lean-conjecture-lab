module

public import ConjectureLab.CollatzDiagonalRadix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Computing parts of the rational expansion independently

The anchor rounds once. The cut rounds at each digit. The table
stores the bounded difference between these two quantities.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Diagonal

variable {H K x y z i j h h' e e' n w a b u d v r X Y m N t c : ℕ}

def anchor (b a X n : ℕ) := ((3^a)^n * X) / (2^b)^n

theorem anchor_bounds (b a X n : ℕ) :
    (2^b)^n * anchor b a X n ≤ (3^a)^n * X ∧
    (3^a)^n * X < (2^b)^n * anchor b a X n + (2^b)^n := by
  unfold anchor
  exact ⟨Nat.mul_div_le _ _,by
    rw [Nat.mul_comm _ (_/_)]
    exact Nat.lt_div_mul_add (by positivity)⟩

/-- Exact inequalities in natural numbers. -/
theorem digit_sandwich (g : 3^a*K + (2^b-1) ≤ 2^b*K)
    (p : x ≤ X) (l : X ≤ x+K) (n : ℕ) :
    (2^b)^n * cut b a x n ≤ (3^a)^n*X ∧
    (3^a)^n*X ≤ (2^b)^n * (cut b a x n+K) := by
  induction n with
  | zero => simpa [cut_zero] using And.intro p l
  | succ n ih =>
    have d := digit_eq b a x n
    have j := Nat.mul_le_mul_left (3^a) ih.1
    have t := Nat.mul_le_mul_left (3^a) ih.2
    have c : digit b a x n ≤ 2^b-1 := by have := digit_bound b a x n; omega
    have k : 3^a*K+digit b a x n ≤ 2^b*K := (Nat.add_le_add_left c _).trans g
    have v := congrArg (fun y => (2^b)^n*y) d
    have s := Nat.mul_le_mul_left ((2^b)^n) k
    rw [pow_succ,pow_succ]
    constructor
    · linarith only [j,v,Nat.zero_le ((2^b)^n * digit b a x n)]
    · linarith only [t,v,s]

theorem digit_distance (g : 3^a*K + (2^b-1) ≤ 2^b*K)
    (p : x ≤ X) (l : X ≤ x+K) (n : ℕ) :
    cut b a x n ≤ anchor b a X n ∧ anchor b a X n ≤ cut b a x n+K := by
  obtain ⟨u,v⟩ := digit_sandwich g p l n
  have k : 0 < (2^b)^n := by positivity
  refine ⟨(Nat.le_div_iff_mul_le k).mpr (by rwa [mul_comm]),?_⟩
  exact Nat.le_of_mul_le_mul_left ((anchor_bounds _ _ _ _).1.trans v) k

theorem anchor_nesting (q : 3^a ≤ 2^b) (X n m : ℕ) :
    anchor b a (anchor b a X n) m ≤ anchor b a X (n+m) ∧
    anchor b a X (n+m) ≤ anchor b a (anchor b a X n) m+1 := by
  obtain ⟨g,u⟩ := anchor_bounds b a X n
  obtain ⟨v,f⟩ := anchor_bounds b a (anchor b a X n) m
  obtain ⟨s,t⟩ := anchor_bounds b a X (n+m)
  have p : 0 < (2^b)^n := by positivity
  have r : 0 < (3^a)^m := by positivity
  have h : 0 < (2^b)^(n+m) := by positivity
  have d := Nat.mul_le_mul_left ((2^b)^n) v
  have e := Nat.mul_le_mul_left ((3^a)^m) g
  have l := Nat.mul_lt_mul_of_pos_left u r
  have j := Nat.mul_lt_mul_of_pos_left f p
  have k := Nat.mul_le_mul_left ((2^b)^n) (Nat.pow_le_pow_left q m)
  rw [pow_add,pow_add] at s t
  constructor
  · apply (Nat.le_div_iff_mul_le h).mpr
    rw [pow_add, pow_add]
    linarith only [d,e]
  · apply Nat.le_of_lt_succ
    apply Nat.lt_of_mul_lt_mul_left
    apply Nat.lt_of_le_of_lt s
    rw [Nat.succ_eq_add_one]
    linarith only [l,j,k]

def bits (b a x : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => digit b a x 0 :: bits b a (cut b a x 1) n

theorem bits_add (b a x n m : ℕ) :
    bits b a x (n+m) = bits b a x n ++ bits b a (cut b a x n) m := by
  induction n generalizing x with
  | zero => simp [bits,cut_zero]
  | succ n ih =>
    rw [Nat.succ_add, bits, bits, List.cons_append, ih]
    rfl

theorem bits_get (b a x j n : ℕ) (h : j < n) :
    (bits b a x n)[j]? = some (digit b a x j) := by
  induction n generalizing x j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [bits,List.getElem?_cons_succ]
      exact ih (cut b a x 1) j (by omega)

theorem cut_shift (b a x q n : ℕ) :
    cut b a (x+(2^b)^n*q) n = cut b a x n + (3^a)^n*q ∧
    bits b a (x+(2^b)^n*q) n = bits b a x n := by
  induction n generalizing x q with
  | zero => simp [cut_zero,bits]
  | succ n ih =>
    have z : 3^a*(x+(2^b)^(n+1)*q) = 2^b*((2^b)^n*(3^a*q)) + 3^a*x := by
      rw [pow_succ]
      ring
    have h : digit b a (x+(2^b)^(n+1)*q) 0=digit b a x 0 := by
      rw [digit,digit,cut_zero,cut_zero,z,Nat.mul_add_mod]
    have k : cut b a (x+(2^b)^(n+1)*q) 1 = cut b a x 1+(2^b)^n*(3^a*q) := by
      rw [cut_succ,cut_succ,cut_zero,cut_zero,z,Nat.mul_add_div (Nat.two_pow_pos _),add_comm]
    have l := ih (cut b a x 1) (3^a*q)
    rw [bits,bits,h,k,l.2]
    change cut b a (cut b a (x+(2^b)^(n+1)*q) 1) n =
      cut b a (cut b a x 1) n + (3^a)^(n+1)*q ∧ _
    rw [k,l.1,pow_succ (3^a),mul_assoc]
    exact ⟨rfl,rfl⟩

theorem anchor_shift (b a X q n : ℕ) :
    anchor b a (X+(2^b)^n*q) n = anchor b a X n + (3^a)^n*q := by
  have t : (3^a)^n*(X+(2^b)^n*q) = (2^b)^n*((3^a)^n*q)+(3^a)^n*X := by ring
  rw [anchor,anchor,t,Nat.mul_add_div (by positivity),add_comm]

end ConjectureLab.Collatz.Diagonal
