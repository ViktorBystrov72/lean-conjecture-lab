module

public import ConjectureLab.CollatzSevenCapacity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Reciprocal weights in a short block of odd inputs

Choose the minimum of the block. Either side of the minimum gives an
integer bound on the number of divisions, rounded in opposite directions.
The resulting estimates use only small powers of two and three.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns.Seven

noncomputable section
open Finset

variable {Y T : ℕ → ℕ} {i j n m z t k b a : ℕ}

def whole (h : ℕ) := (3^h : ℕ).log2

def right (h : ℕ) := (1000*2^(whole h)+(3^h-1)) / 3^h

def left (h : ℕ) :=
  (1000*(10^15+h)*3^h + (10^15*2^(whole h+1)-1)) / (10^15*2^(whole h+1))

def score (a i : ℕ) := if i < a then left (a-i) else right (i-a)

def total (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => total a n + score a n

theorem total_sum (a n : ℕ) : total a n = ∑ i ∈ range n, score a i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,sum_range_succ,ih]

private theorem bounds : ∀ h : Fin 46, let n := h.val
    (10^15+n)*3^n < 10^15*2^(whole n+1) ∧
    1000*2^(whole n) ≤ right n * 3^n ∧
    (0 < n → 2^(whole n) < 3^n ∧
      1000*(10^15+n)*3^n ≤ left n * (10^15*2^(whole n+1))) := by
  decide +kernel

private theorem right_nat (l : n < 46) (p : H ≤ m) (q : m ≤ z)
    (lo : 3^n*m ≤ 2^t*z) (hi : 10^15*2^t*z ≤ (10^15+n)*3^n*m) :
    1000*H ≤ right n*z := by
  obtain ⟨a,b,_⟩ := bounds ⟨n,l⟩
  have y : 0 < m := (by decide : 0 < H).trans_le p
  have w : t ≤ whole n := by
    by_contra! d
    have f := Nat.mul_le_mul (Nat.mul_le_mul_left (10^15)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show whole n+1 ≤ t by omega))) q
    exact (Nat.mul_lt_mul_of_pos_right a y).not_ge (f.trans hi)
  have v := Nat.mul_le_mul_right z (Nat.pow_le_pow_right (by decide : 0 < 2) w)
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 3^n)
  linarith only [Nat.mul_le_mul_right z b,Nat.mul_le_mul_left 1000 lo,
    Nat.mul_le_mul_left 1000 v,Nat.mul_le_mul_left (1000*3^n) p]

private theorem left_nat (l : n < 46) (d : 0 < n) (p : H ≤ m) (q : m ≤ z)
    (lo : 3^n*z ≤ 2^t*m) (hi : 10^15*2^t*m ≤ (10^15+n)*3^n*z) :
    1000*H ≤ left n*z := by
  obtain ⟨a,b⟩ := (bounds ⟨n,l⟩).2.2 d
  have y : 0 < m := (by decide : 0 < H).trans_le p
  have w : whole n+1 ≤ t := by
    by_contra! f
    have e := Nat.mul_le_mul_right m
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show t ≤ whole n by omega))
    exact (Nat.mul_lt_mul_of_pos_right a y).not_ge
      (((Nat.mul_le_mul_left _ q).trans lo).trans e)
  have v := Nat.mul_le_mul (Nat.mul_le_mul_left (10^15)
    (Nat.pow_le_pow_right (by decide : 0 < 2) w)) p
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 10^15*2^(whole n+1))
  linarith only [Nat.mul_le_mul_right z b,Nat.mul_le_mul_left 1000 (v.trans hi)]

private theorem score_nat (r : Run Y T) (l : n ≤ 46) (h : ∀ i < n, H ≤ Y i)
    (v : a < n) (w : i < n) (p : Y a ≤ Y i) :
    1000 * H ≤ score a i * Y i := by
  unfold score
  split
  · rename_i d
    have e := (r.shift i).window (n:=a-i) (by omega) (fun j hj => h _ (by omega))
    simp only [Nat.add_zero,Nat.add_sub_of_le d.le] at e
    exact left_nat (by omega) (by omega) (h _ v) p e.1 e.2
  rename_i d
  have e := (r.shift a).window (n:=i-a) (by omega) (fun j hj => h _ (by omega))
  simp only [Nat.add_zero,Nat.add_sub_of_le (not_lt.mp d)] at e
  exact right_nat (by omega) (h _ v) p e.1 e.2

theorem block (r : Run Y T) (p : 0 < n) (l : n ≤ 46)
    (h : ∀ i < n, H ≤ Y i) (q : ∀ j : Fin n, total j.val n ≤ b) :
    1000 * ∑ i ∈ range n, mass (Y i) ≤ (b:ℝ) := by
  obtain ⟨a,v,d⟩ := exists_min_image (range n) Y ⟨0,mem_range.mpr p⟩
  have z := mem_range.mp v
  have e := q ⟨a,z⟩
  rw [total_sum] at e
  have f : (∑ i ∈ range n, (score a i:ℝ)) ≤ b := by exact_mod_cast e
  rw [mul_sum]
  refine le_trans (sum_le_sum ?_) f
  intro i u
  have w : (0:ℝ) < Y i :=
    Nat.cast_pos.mpr ((by decide : 0 < H).trans_le (h i (mem_range.mp u)))
  rw [mass,← mul_div_assoc,div_le_iff₀ w]
  exact_mod_cast score_nat r l h z (mem_range.mp u) (d i u)

end
end ConjectureLab.Collatz.Returns.Seven
