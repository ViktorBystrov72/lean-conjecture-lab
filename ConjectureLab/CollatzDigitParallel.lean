module

public import ConjectureLab.CollatzDigitSplit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Balanced conversion to rational base

The two halves have independent inputs. Only an index from a
finite set passes from the left table to the right table.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Diagonal

variable {K x y z i j e n w a b u d v r X Y m N t c : ℕ}

/-- The input and output offsets are measured downwards from the anchor. -/
def row (b a X n c : ℕ) : ℕ × List ℕ :=
  (anchor b a X n - cut b a (X-c) n, bits b a (X-c) n)

theorem row_bound (g : 3^a*K + (2^b-1) ≤ 2^b*K)
    (p : c ≤ X) (h : c ≤ K) (n : ℕ) :
    (row b a X n c).1 ≤ K ∧ (row b a X n c).1 ≤ anchor b a X n ∧
    anchor b a X n - (row b a X n c).1 = cut b a (X-c) n := by
  obtain ⟨l,r⟩ := digit_distance g (Nat.sub_le X c) (by omega) n
  simp only [row]
  omega

def delta (b a X n m : ℕ) :=
  anchor b a X (n+m) - anchor b a (anchor b a X n) m

theorem delta_le (q : 3^a ≤ 2^b) (X n m : ℕ) : delta b a X n m ≤ 1 := by
  have := anchor_nesting q X n m
  unfold delta
  omega

theorem row_add (q : 3^a ≤ 2^b) (g : 3^a*K + (2^b-1) ≤ 2^b*K)
    (p : c ≤ X) (h : c ≤ K) (n m : ℕ) :
    row b a X (n+m) c =
      let L := row b a X n c
      let R := row b a (anchor b a X n) m L.1
      (R.1 + delta b a X n m, L.2 ++ R.2) := by
  dsimp only
  obtain ⟨_,l,v⟩ := row_bound g p h n
  have r := (digit_distance g (Nat.sub_le (anchor b a X n) (row b a X n c).1)
    (by have := (row_bound g p h n).1; omega) m).1
  rw [v] at r
  have z := (anchor_nesting q X n m).1
  change anchor b a X n - (anchor b a X n - cut b a (X-c) n) = _ at v
  simp only [row,delta,v,bits_add b a _ n m,cut_add b a _ n m,Prod.mk.injEq,and_true]
  omega

theorem row_shift (p : c ≤ X) (b a n v : ℕ) :
    row b a (X+(2^b)^n*v) n c = row b a X n c := by
  have g : X+(2^b)^n*v-c = (X-c)+(2^b)^n*v := by omega
  obtain ⟨l,r⟩ := cut_shift b a (X-c) v n
  rw [row,row,g,l,r,anchor_shift,Nat.add_sub_add_right]

def small (b K X n : ℕ) := min K X + (X-K) % (2^b)^n

theorem small_size (b K X n : ℕ) : small b K X n < K + (2^b)^n := by
  unfold small
  have := Nat.mod_lt (X-K) (by positivity : 0 < (2^b)^n)
  omega

theorem small_index (p : c ≤ X) (h : c ≤ K) (b n : ℕ) : c ≤ small b K X n := by
  exact (le_min h p).trans (Nat.le_add_right _ _)

theorem row_small (p : c ≤ X) (h : c ≤ K) (b a n : ℕ) :
    row b a (small b K X n) n c = row b a X n c := by
  have u := row_shift (small_index p h b n) b a n ((X-K)/(2^b)^n)
  have v : small b K X n + (2^b)^n*((X-K)/(2^b)^n) = X := by
    have := Nat.mod_add_div (X-K) ((2^b)^n)
    unfold small
    omega
  rw [v] at u
  exact u.symm

/-- The table for 2^j digits uses rows 0 through min(K,X). -/
def parallel (b a K : ℕ) : ℕ → ℕ → ℕ → ℕ × List ℕ
  | 0, X, c => row b a (small b K X 1) 1 c
  | j+1, X, c =>
    let n := 2^j
    let X' := small b K X (n+n)
    let Y := anchor b a X' n
    let left := parallel b a K j X'
    let right := parallel b a K j Y
    let L := left c
    let R := right L.1
    (R.1 + delta b a X' n n, L.2 ++ R.2)

theorem parallel_row (q : 3^a ≤ 2^b) (g : 3^a*K + (2^b-1) ≤ 2^b*K)
    (p : c ≤ X) (h : c ≤ K) (j : ℕ) :
    parallel b a K j X c = row b a X (2^j) c := by
  induction j generalizing X c with
  | zero => exact row_small p h b a 1
  | succ j ih =>
    let n := 2^j
    let X' := small b K X (n+n)
    have u : c ≤ X' := small_index p h _ _
    have l := ih u h
    obtain ⟨s,t,_⟩ := row_bound g u h n
    have r := ih t s
    rw [parallel,pow_succ,Nat.mul_two]
    rw [l,r,← row_small p h b a (n+n)]
    exact (row_add q g u h n n).symm

theorem parallel_digits (q : 3^a ≤ 2^b) (g : 3^a*K + (2^b-1) ≤ 2^b*K)
    (i j x : ℕ) (l : i < 2^j) :
    (parallel b a K j x 0).2[i]? = some (digit b a x i) := by
  rw [parallel_row q g (Nat.zero_le x) (Nat.zero_le K)]
  exact bits_get b a x i _ l

end ConjectureLab.Collatz.Diagonal
