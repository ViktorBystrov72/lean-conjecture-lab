module

public import ConjectureLab.CollatzSparseValleySearch
public import ConjectureLab.LogTwoThreeDigits
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Compact exact comparisons up to a given denominator

A single rational approximation separates every pair of powers
needed to build a Farey bracket. The integer margin also gives a
lower bound on the corresponding positive logarithmic gap.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive

open LogTwoThree

section

structure Signal where
  H : ℕ
  W : ℕ

namespace Signal

variable {S : Signal} {p u P j : ℕ}

structure Safe (S : Signal) (P : ℕ) : Prop where
  size : 4096*P^16 ≤ S.H
  low : S.W*Real.log 2 ≤ S.H*Real.log 3 + 2*Real.log 2
  high : S.H*Real.log 3 ≤ S.W*Real.log 2

def precision (P : ℕ) := 12+16*Nat.clog 2 P

def make (P : ℕ) : Signal :=
  let j := precision P
  ⟨2^j,Digits.binary j+2⟩

theorem safe (P : ℕ) : (make P).Safe P := by
  obtain ⟨a,b⟩ := Digits.enclosure (precision P)
  constructor
  · have u := Nat.mul_le_mul_left 4096 (Nat.pow_le_pow_left
      (Nat.le_pow_clog (by decide : 1<2) P) 16)
    refine u.trans_eq ?_
    change 4096*(2^Nat.clog 2 P)^16=2^precision P
    rw [precision,pow_add,mul_comm 16,pow_mul]
    rfl
  · dsimp only [make]
    push_cast
    linarith only [a]
  dsimp only [make]
  push_cast
  exact b

theorem Safe.hpos (f : S.Safe P) (pos : 0 < P) : 0 < S.H :=
  lt_of_lt_of_le (by positivity) f.size

theorem Safe.lower (f : S.Safe P) (p u : ℕ) :
    ((p:ℝ)*S.H-u*S.W)*Real.log 2 ≤ S.H * diff p u := by
  unfold diff
  linarith only [mul_le_mul_of_nonneg_left f.high (Nat.cast_nonneg (α:=ℝ) u)]

theorem Safe.upper (f : S.Safe P) (p u : ℕ) :
    S.H * diff p u ≤ ((p:ℝ)*S.H-u*S.W+2*u)*Real.log 2 := by
  unfold diff
  linarith only [mul_le_mul_of_nonneg_left f.low (Nat.cast_nonneg (α:=ℝ) u)]

theorem Safe.separation (f : S.Safe P) (pos : 0 < p) (le : p ≤ P) (u : ℕ) :
    256*(p:ℝ) ≤ S.H*|diff p u| := by
  have s : 4096*(p:ℝ)^16 ≤ S.H := by
    exact_mod_cast (Nat.mul_le_mul_left 4096 (Nat.pow_le_pow_left le 16)).trans f.size
  have t := mul_le_mul_of_nonneg_left (uniform_bound pos u) (Nat.cast_nonneg (α:=ℝ) S.H)
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<16*(p:ℝ)^15)
  linarith only [s,t]

theorem Safe.margin (f : S.Safe P) (pos : 0 < p) (le : p ≤ P) (odd : u ≤ p)
    (small : 3^u < 2^p) : u*S.W+254*p ≤ p*S.H := by
  have g := Real.log_lt_log (by positivity) (show (3:ℝ)^u < 2^p by exact_mod_cast small)
  rw [Real.log_pow,Real.log_pow] at g
  have r := f.separation pos le u
  rw [abs_of_pos (show 0 < diff p u from sub_pos.mpr g)] at r
  have a := mul_le_mul_of_nonneg_right
    (show (u:ℝ) ≤ p by exact_mod_cast odd) HeightGrid.log_two_pos.le
  have b := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)) (Nat.cast_nonneg (α:=ℝ) p)
  apply Nat.cast_le (α:=ℝ) |>.mp
  push_cast
  apply le_of_mul_le_mul_right _ HeightGrid.log_two_pos
  linarith only [r,a,b,f.upper p u]

theorem Safe.below (f : S.Safe P) (pos : 0 < p) (le : p ≤ P) (odd : u ≤ p)
    (small : 3^u < 2^p) : u*S.W < p*S.H := by
  have t := f.margin pos le odd small
  omega

theorem Safe.above (f : S.Safe P) (pos : 0 < p) (le : p ≤ P)
    (large : 2^p < 3^u) : p*S.H < u*S.W := by
  have g := Real.log_lt_log (by positivity) (show (2:ℝ)^p < 3^u by exact_mod_cast large)
  rw [Real.log_pow,Real.log_pow] at g
  have r := (f.lower p u).trans_lt (mul_neg_of_pos_of_neg
    (by exact_mod_cast f.hpos (pos.trans_le le) : (0:ℝ) < S.H)
    (show diff p u < 0 from sub_neg.mpr g))
  exact_mod_cast (sub_neg.mp (neg_of_mul_neg_left r HeightGrid.log_two_pos.le))

theorem Safe.sign (f : S.Safe P) (pos : 0 < p) (le : p ≤ P) (odd : u ≤ p) :
    (3^u < 2^p ↔ u*S.W < p*S.H) ∧ (2^p < 3^u ↔ p*S.H < u*S.W) := by
  rcases lt_or_gt_of_ne (Markers.powers_ne pos u) with lo|hi
  · have h := f.below pos le odd lo
    exact ⟨iff_of_true lo h,iff_of_false lo.not_gt h.not_gt⟩
  have h := f.above pos le hi
  exact ⟨iff_of_false hi.not_gt h.not_gt,iff_of_true hi h⟩

end Signal
namespace Signal

variable {S : Signal} {p u P : ℕ}

def delta (S : Signal) (p u : ℕ) := p*S.H-u*S.W

theorem Safe.accuracy (f : S.Safe P) (pos : 0 < p) (le : p ≤ P) (odd : u ≤ p)
    (small : 3^u < 2^p) :
    693*(S.delta p u:ℝ) ≤ 1000*S.H*diff p u ∧
      100000*(S.H:ℝ)*diff p u ≤ 101*693*S.delta p u := by
  have l : (u:ℝ)*S.W+254*p ≤ p*S.H := by exact_mod_cast f.margin pos le odd small
  have a : (u:ℝ) ≤ p := by exact_mod_cast odd
  have e : (S.delta p u:ℝ) = (p:ℝ)*S.H-u*S.W := by
    rw [delta,Nat.cast_sub (f.below pos le odd small).le]
    push_cast
    rfl
  have v := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
    (Nat.cast_nonneg (α:=ℝ) (S.delta p u))
  have w := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
    (show (0:ℝ) ≤ S.delta p u + 2*u by positivity)
  rw [e] at v w ⊢
  exact ⟨by linarith only [v,f.lower p u,l,Nat.cast_nonneg (α:=ℝ) p],
    by linarith only [w,f.upper p u,l,a,Nat.cast_nonneg (α:=ℝ) p]⟩

def cutoff (S : Signal) (F : Farey) (k : ℕ) := 1000*k*S.H/(693*S.delta F.q F.a)+1

end Signal

variable {F : Farey} {S : Signal} {P z p k : ℕ}

theorem Minimum.signal (e : Minimum z p) (few : ABC.valleys p z ≤ k)
    (f : S.Safe P) (ok : F.Covers P) (short : p < P) : z < S.cutoff F k := by
  have h := e.log_charge few
  rw [abs_of_pos e.positive_diff] at h
  have a := (mul_le_mul_of_nonneg_left
    (ok.toValid.best e.long (short.trans_le ok.span) e.powers)
    (Nat.cast_nonneg (α:=ℝ) z)).trans h
  have v := f.accuracy ok.qpos ok.leftShort.le (Markers.binary_longer ok.left).le ok.left
  have w := f.below ok.qpos ok.leftShort.le (Markers.binary_longer ok.left).le ok.left
  have dp : 0 < S.delta F.q F.a := Nat.sub_pos_of_lt w
  apply Nat.lt_succ_of_le
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < 693*S.delta F.q F.a)).mpr
  apply Nat.cast_le (α:=ℝ) |>.mp
  push_cast
  linarith only [mul_le_mul_of_nonneg_left v.1 (Nat.cast_nonneg (α:=ℝ) z),
    mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α:=ℝ) S.H)]

theorem Signal.Safe.tight (f : S.Safe P) (ok : F.Covers P) (k : ℕ) :
    100*((S.cutoff F k-1:ℕ):ℝ)*diff F.q F.a ≤ 101*k := by
  have l := f.accuracy ok.qpos ok.leftShort.le (Markers.binary_longer ok.left).le ok.left
  have u := Nat.div_mul_le_self (1000*k*S.H) (693*S.delta F.q F.a)
  have v : ((S.cutoff F k-1:ℕ):ℝ)*(693*S.delta F.q F.a) ≤ 1000*k*S.H := by
    rw [Signal.cutoff,Nat.add_sub_cancel]
    exact_mod_cast u
  have h : (0:ℝ) < S.H := by exact_mod_cast f.hpos (ok.qpos.trans ok.leftShort)
  apply le_of_mul_le_mul_right _ h
  linarith only [v, mul_le_mul_of_nonneg_left l.2 (Nat.cast_nonneg (α:=ℝ) (S.cutoff F k-1))]

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive
