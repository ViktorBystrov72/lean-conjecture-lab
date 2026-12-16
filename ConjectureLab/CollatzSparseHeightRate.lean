module

public import ConjectureLab.CollatzSparseHeightBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# An explicit two-sided estimate at a finite argument

Let U be the binary logarithm of one plus the length ratio. The
pointwise bounds imply

  (n - 65 - 21 ⌈log₂ n⌉) U ≤ 8 log₂(7/4) k

whenever 2^n ≤ max(k,U). The subtraction on the left is truncated.
If 2^n ≤ U, the coefficient 21 can be replaced by 20.
Both the direct and inverse asymptotic constants follow.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid

open HeightIncrements

noncomputable section

variable {U : ℝ} {k m n s l x t p r : ℕ}

/-- A common bound for forward time and near returns. -/
def Estimate (k : ℕ) (U : ℝ) : Prop :=
  ∀ m : ℕ, 0 < m →
    U ≤ 39 + 2*bits m + ((groupCount k m:ℝ)+1)*slope + overhead m

theorem slope_half : 1 ≤ 2*slope := by
  have h := bits_mono (by positivity) (show (2:ℝ)^1 ≤ (7/4)^2 by norm_num)
  rw [bits_two,bits_pow] at h
  norm_num only [Nat.cast_ofNat,Nat.cast_one] at h
  exact h

theorem low_order (pm : 0 < m) :
    39 + 2*bits m + 2*slope ≤ (overhead m:ℝ) := by
  have a : (m:ℝ) ≤ 2^m := by exact_mod_cast (Nat.lt_two_pow_self (n:=m)).le
  have b := bits_mono (by positivity) a
  rw [bits_two] at b
  have c : 43*m ≤ overhead m := by
    unfold overhead
    refine (Nat.mul_le_mul_right m (show 43 ≤ 2^113 by norm_num)).trans ?_
    exact (Nat.le_mul_of_pos_right _ (by positivity : 0 < (m+1)^18)).trans
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  have d : (43:ℝ)*m ≤ overhead m := by exact_mod_cast c
  have one : (1:ℝ) ≤ m := by exact_mod_cast pm
  linarith only [b,slope_lt,d,one]

theorem groupCount_cost (k m : ℕ) : m*groupCount k m ≤ k+m := by
  unfold groupCount
  rw [mul_comm]
  exact (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)

theorem Estimate.pay (e : Estimate k U) (pm : 0 < m) :
    (8:ℝ)*m*U ≤ 8*slope*k + (↑(16*m*overhead m:ℕ):ℝ) := by
  have main := mul_le_mul_of_nonneg_left (e m pm) (Nat.cast_nonneg (α:=ℝ) m)
  have a := mul_le_mul_of_nonneg_left (low_order pm) (Nat.cast_nonneg (α:=ℝ) m)
  have g : (m:ℝ)*groupCount k m ≤ k+m := by exact_mod_cast groupCount_cost k m
  have b := mul_le_mul_of_nonneg_right g slope_pos.le
  push_cast
  linarith only [main,a,b]

/-- The factor 8 in the group size saves 57 bits in the polynomial
part of the overhead. -/
theorem charge_identity (s m : ℕ) :
    s*(16*m*overhead m) =
      2^57*s*(8*m)*(8*m)*(8*(m+1))^18*2^(8*m) := by
  unfold overhead
  rw [mul_pow 8]
  generalize m+1 = q
  ring

theorem charge_le (room : 8*(m+1) ≤ n)
    (fits : 8*m+57+20*Nat.clog 2 n + Nat.clog 2 s ≤ n) :
    s*(16*m*overhead m) ≤ 2^n := by
  let c := Nat.clog 2 n
  have h : 8*(m+1) ≤ 2^c := room.trans (Nat.le_pow_clog (by decide) n)
  have h' : 8*m ≤ 2^c := by omega
  have q : s ≤ 2^Nat.clog 2 s := Nat.le_pow_clog (by decide) s
  rw [charge_identity]
  apply (Nat.mul_le_mul_right (2^(8*m))
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (2^57) q) h') h') (Nat.pow_le_pow_left h 18))).trans
  rw [← pow_mul,← pow_add,← pow_add,← pow_add,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold c
  omega

def discount (n s : ℕ) := 65 + 20*Nat.clog 2 n + Nat.clog 2 s

/-- Inverse bound with an optional multiplier in the scale condition. -/
theorem Estimate.at_scale (e : Estimate k U) (ps : 0 < s) (start : 2^n ≤ (s:ℝ)*U) :
    (↑(n - discount n s : ℕ):ℝ)*U ≤ 8*slope*k := by
  have un : 0 ≤ U := nonneg_of_mul_nonneg_right
    ((by positivity : (0:ℝ) ≤ 2^n).trans start) (by positivity : (0:ℝ) < s)
  by_cases small : n ≤ discount n s
  · rw [Nat.sub_eq_zero_of_le small,Nat.cast_zero,zero_mul]
    have := slope_pos
    positivity
  let b := 57+20*Nat.clog 2 n + Nat.clog 2 s
  let m := (n-b)/8
  have eq : discount n s = b+8 := by unfold discount b; omega
  have pm : 0 < m := by unfold m; omega
  have room : 8*(m+1) ≤ n := by unfold m b; omega
  have fits : 8*m+57+20*Nat.clog 2 n + Nat.clog 2 s ≤ n := by unfold m b; omega
  have paid : (s:ℝ)*(↑(16*m*overhead m:ℕ):ℝ) ≤ 2^n := by
    exact_mod_cast charge_le room fits
  have loss := (mul_le_mul_iff_right₀ (by positivity : (0:ℝ)<s)).mp (paid.trans start)
  have step : (↑(n-discount n s:ℕ):ℝ)+1 ≤ 8*m := by
    exact_mod_cast (show n-discount n s+1 ≤ 8*m by unfold m; omega)
  have total := mul_le_mul_of_nonneg_right step un
  linarith only [total,loss,e.pay pm]

theorem Estimate.inverse (e : Estimate k U) (start : (2:ℝ)^n ≤ U) :
    (↑(n - (65 + 20*Nat.clog 2 n) : ℕ):ℝ)*U ≤ 8*slope*k := by
  have v := e.at_scale (s:=1) (n:=n) (by decide) (by simpa using start)
  simpa only [discount,Nat.clog_one_right,Nat.add_zero] using v

theorem direct_trivial (un : 0 ≤ U) (a : n*U ≤ (k:ℝ)) (q : ℕ) :
    (↑(n-q:ℕ):ℝ)*U ≤ 8*slope*k := by
  have u : (↑(n-q:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n q
  have w : 1 ≤ 8*slope := by linarith only [slope_half]
  exact (mul_le_mul_of_nonneg_right u un).trans
    (a.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) w))

theorem Estimate.direct (e : Estimate k U) (un : 0 ≤ U) (start : (2:ℝ)^n ≤ k) :
    (↑(n - (65 + 21*Nat.clog 2 n) : ℕ):ℝ)*U ≤ 8*slope*k := by
  rcases le_or_gt (n*U) (k:ℝ) with small|large
  · exact direct_trivial un small _
  have pn : 0 < n := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,zero_mul] at large
    exact (Nat.cast_nonneg k).not_gt large
  have v := e.at_scale pn (start.trans large.le)
  rwa [show discount n n = 65 + 21*Nat.clog 2 n by unfold discount; omega] at v

theorem Estimate.rate (e : Estimate k U) (un : 0 ≤ U)
    (start : (2:ℝ)^n ≤ max (k:ℝ) U) :
    (↑(n - (65 + 21*Nat.clog 2 n) : ℕ):ℝ)*U ≤ 8*slope*k := by
  rcases le_max_iff.mp start with lo|lo
  · exact e.direct un lo
  have le : n - (65 + 21*Nat.clog 2 n) ≤ n - (65 + 20*Nat.clog 2 n) := by omega
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast le) un).trans (e.inverse lo)

end
end ConjectureLab.Collatz.Sparse.HeightGrid
