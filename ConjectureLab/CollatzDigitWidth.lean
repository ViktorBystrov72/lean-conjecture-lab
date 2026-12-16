module

public import ConjectureLab.CollatzDigitParallel
public import ConjectureLab.CollatzDigitClock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Sufficient precision and recovery of the short leading quotient -/

@[expose] public section
namespace ConjectureLab.Collatz.Diagonal

variable {P S H K x y z i j e n w a b u d v r X Y m N t c : ℕ}

theorem bernoulli (q : P < S) (n : ℕ) : (P+n)*P^n ≤ P*S^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have g := Nat.mul_le_mul_right P ih
    have h := Nat.mul_le_mul_left P (Nat.pow_le_pow_left q.le n)
    have t := Nat.mul_le_mul_left (P*S^n) q
    rw [pow_succ,pow_succ]
    linarith only [g,h,t]

theorem enough_power (q : P < S) (p : 0 < P) : 2*P^P ≤ S^P := by
  apply Nat.le_of_mul_le_mul_left _ p
  linarith only [bernoulli q P]

theorem cheap_rows (q : 3^a < 2^b) :
    3^a*(2^b-1) + (2^b-1) ≤ 2^b*(2^b-1) := by
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ q

theorem cut_limit (q : 3^a < 2^b) (g : 2*(3^a)^w ≤ (2^b)^w) (x : ℕ) :
    cut b a x (w*Nat.clog 2 (x+1)) = 0 := by
  let n := Nat.clog 2 (x+1)
  have t := Nat.pow_le_pow_left g n
  rw [mul_pow,← pow_mul (3^a) w n,← pow_mul (2^b) w n] at t
  have r : x < 2^n := Nat.le_pow_clog (by decide : 1 < 2) (x+1)
  have h := Nat.mul_lt_mul_of_pos_right r (by positivity : 0 < (3^a)^(w*n))
  have k := (digit_sandwich (cheap_rows q) (le_refl x) (Nat.le_add_right _ _) (w*n)).1
  by_contra! e
  have u := Nat.le_mul_of_pos_right ((2^b)^(w*n))
    (show 0 < cut b a x (w*n) from Nat.pos_of_ne_zero e)
  linarith only [t,h,k,u]

theorem length_limit (q : 3^a < 2^b) (len : WordLength b a x N) :
    N ≤ 3^a*Nat.clog 2 (x+1) :=
  len.zero.mp (cut_limit q (enough_power q (by positivity)) x)

theorem digit_late (len : WordLength b a x N) (h : N ≤ i) :
    digit b a x i = 0 := by simp [digit,len.zero.mpr h]

theorem digit_last (len : WordLength b a x (i+1)) : 0 < digit b a x i := by
  have t := digit_eq b a x i
  rw [len.1,mul_zero,zero_add] at t
  exact t ▸ Nat.mul_pos (by positivity) (len.2 i (Nat.lt_succ_self _))

def restore (b a : ℕ) : List ℕ → ℕ
  | [] => 0
  | d::ds => (2^b * restore b a ds+d) / 3^a

theorem restore_bits (l : cut b a x n=0) :
    restore b a (bits b a x n) = x := by
  induction n generalizing x with
  | zero => exact l.symm
  | succ n ih =>
    have v := ih (x:=cut b a x 1) l
    rw [bits,restore,v,← digit_eq b a x 0,cut_zero,Nat.mul_div_cancel_left _ (by positivity)]

theorem bits_length (b a x n : ℕ) : (bits b a x n).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [bits,List.length_cons,ih]

theorem bits_take (l : m ≤ n) : (bits b a x n).take m=bits b a x m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [bits_add]
  exact List.take_left' (bits_length b a x m)

theorem suffix_value (l : m ≤ n) (f : cut b a x n=0) :
    restore b a ((bits b a x n).drop m) = cut b a x m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [cut_add] at f
  rw [bits_add,List.drop_left' (bits_length b a x m)]
  exact restore_bits f

/-- Consecutive transitions compose as functions. -/
def collect (b a H v : ℕ) (digits : List ℕ) : Option (ℕ × ℕ) :=
  digits.foldl
    (fun s d => s.bind fun t => feed b a H v d t.1 t.2)
    (some (H,0))

theorem collect_eq (b a H v x n : ℕ) :
    collect b a H v (bits b a x n) = run b a H v x n := by
  unfold collect
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [bits_add b a x n 1,List.foldl_append,ih,run]
    rfl

end ConjectureLab.Collatz.Diagonal
