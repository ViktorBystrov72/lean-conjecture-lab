module

public import ConjectureLab.CollatzDigitSelection
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Translating both clock residues at a prescribed change of scale

Round up in a unimodular basis. Both coordinate errors are nonnegative
and the logarithmic error is a difference of two small quantities.
-/

@[expose] public section
namespace ConjectureLab.Collatz.ClockLaw
open Real LogTwoThree
noncomputable section

variable {p d q e m n H : ℕ} {a b : ℝ}

private theorem natural {z : ℤ} {x : ℝ} (h : (z:ℝ) = x) (l : 0 ≤ x) :
    ∃ i : ℕ, (i:ℝ) = x := by
  have p : 0 ≤ (z:ℝ) := l.trans_eq h.symm
  have q : 0 ≤ z := by exact_mod_cast p
  refine ⟨z.toNat,?_⟩
  rwa [← Int.cast_natCast,Int.toNat_of_nonneg q]

private theorem rounded (h : Pair p d q e) (l : 0 ≤ a) (r : 0 ≤ b) :
    ∃ (P D : ℕ) (x y : ℝ), 0 ≤ x ∧ x < 1 ∧ 0 ≤ y ∧ y < 1 ∧
      (P:ℝ) = a + x*p + y*q ∧ (D:ℝ) = b + x*d + y*e := by
  let u := a*e-b*q
  let v := b*p-a*d
  let x := (⌈u⌉:ℝ)-u
  let y := (⌈v⌉:ℝ)-v
  have lx : 0 ≤ x := sub_nonneg.mpr (Int.le_ceil u)
  have ly : 0 ≤ y := sub_nonneg.mpr (Int.le_ceil v)
  have t : (p:ℝ)*e = q*(d:ℝ)+1 := by exact_mod_cast h.det
  have first : ((⌈u⌉*p+⌈v⌉*q:ℤ):ℝ) = a + x*p + y*q := by
    push_cast
    unfold x y u v
    linear_combination a*t
  have second : ((⌈u⌉*d+⌈v⌉*e:ℤ):ℝ) = b + x*d + y*e := by
    push_cast
    unfold x y u v
    linear_combination b*t
  obtain ⟨P,hP⟩ := natural first (by positivity)
  obtain ⟨D,hD⟩ := natural second (by positivity)
  exact ⟨P,D,x,y,lx,by unfold x; linarith only [Int.ceil_lt_add_one u],
    ly,by unfold y; linarith only [Int.ceil_lt_add_one v],hP,hD⟩

theorem Pair.offset (h : Pair p d q e) (hm : 0 < m) (l : 0 ≤ a) (r : 0 ≤ b) (i j : ℕ) :
    ∃ (P D : ℕ) (x y : ℝ), P ≡ i [MOD m] ∧ D ≡ j [MOD m] ∧
      0 ≤ x ∧ x ≤ m ∧ 0 ≤ y ∧ y ≤ m ∧
      (P:ℝ) = a + x*p + y*q ∧ (D:ℝ) = b + x*d + y*e := by
  obtain ⟨P,D,x,y,lx,x1,ly,y1,hP,hD⟩ := rounded h l r
  obtain ⟨a',f⟩ := difference hm P i
  obtain ⟨b',g⟩ := difference hm D j
  obtain ⟨k,u,z,v,s,t⟩ := h.span hm a' b'
  refine ⟨k*p+z*q+P,k*d+z*e+D,x+k,y+z,(s.add_right P).trans f,(t.add_right D).trans g,
    by positivity,?_,by positivity,?_,?_,?_⟩
  · have c : (k:ℝ) + 1 ≤ m := by exact_mod_cast u
    linarith only [x1,c]
  · have c : (z:ℝ) + 1 ≤ m := by exact_mod_cast v
    linarith only [y1,c]
  · push_cast
    rw [hP]
    ring
  push_cast
  rw [hD]
  ring

private theorem real_offset (θ : ℝ) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a*log 2-b*log 3 = θ ∧ a+4*b ≤ 4*|θ| := by
  have l : 0 < log 2 := log_pos (by norm_num)
  have r : 0 < log 3 := log_pos (by norm_num)
  rcases le_total 0 θ with u | u
  · refine ⟨θ/log 2,0,by positivity,le_rfl,by rw [div_mul_cancel₀ _ l.ne',zero_mul,sub_zero],?_⟩
    rw [abs_of_nonneg u,mul_zero,add_zero,div_le_iff₀ l]
    linarith only [u,mul_le_mul_of_nonneg_left log_two_gt_d9.le u]
  refine ⟨0,-θ/log 3,le_rfl,div_nonneg (neg_nonneg.mpr u) r.le,
    by rw [div_mul_cancel₀ _ r.ne',zero_mul,zero_sub,neg_neg],?_⟩
  rw [abs_of_nonpos u,zero_add,← mul_div_assoc,div_le_iff₀ r]
  linarith only [u,mul_le_mul_of_nonneg_left log_three_gt_d9.le (neg_nonneg.mpr u)]

private theorem mixed_error (h : Pair p d q e) (hn : 0 < n)
    (g : n*|diff p d| ≤ 1) (f : n*|diff q e| ≤ 1)
    (lx : 0 ≤ a) (ux : a ≤ m) (ly : 0 ≤ b) (uy : b ≤ m) :
    |a*diff p d + b*diff q e| ≤ (m:ℝ)/n := by
  rw [abs_of_pos h.left] at g
  rw [abs_of_neg h.right] at f
  have l := mul_le_mul_of_nonneg_left g lx
  have r := mul_le_mul_of_nonneg_left f ly
  have t := mul_nonneg (show 0 ≤ a*n by positivity) h.left.le
  have w := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ b*n by positivity) h.right.le
  rw [le_div_iff₀ (by positivity),← abs_of_pos (by positivity : 0 < (n:ℝ)),← abs_mul,abs_le]
  constructor <;> linarith only [l,r,t,w,ux,uy]

/-- Control the residue, the logarithmic displacement and the cost of
the displacement with a single pair of nonnegative translations. -/
theorem inhomogeneous (hn : 0 < n) (h : Accuracy n H) (hm : 0 < m)
    (θ : ℝ) (i j : ℕ) :
    ∃ P D : ℕ, P ≡ i [MOD m] ∧ D ≡ j [MOD m] ∧
      |diff P D - θ| ≤ (m:ℝ)/n ∧ (P:ℝ)+4*D ≤ 10*m*H+4*|θ| := by
  obtain ⟨p,d,q,e,r,w,v,l,g⟩ := small_basis hn h
  obtain ⟨a,b,la,lb,eq,cap⟩ := real_offset θ
  obtain ⟨P,D,x,y,s,t,lx,ux,ly,uy,hP,hD⟩ := r.offset hm la lb i j
  refine ⟨P,D,s,t,?_,?_⟩
  · have z : diff P D - θ = x*diff p d + y*diff q e := by
      unfold diff
      rw [hP,hD,← eq]
      ring
    rw [z]
    exact mixed_error r hn l g lx ux ly uy
  have k {u : ℕ} {z : ℝ} (f : u ≤ H) (_a : 0 ≤ z) (b : z ≤ m) : z*u ≤ (m:ℝ)*H :=
    mul_le_mul b (by exact_mod_cast f) (by positivity) (by positivity)
  rw [hP,hD]
  linarith only [cap,k w lx ux,k (r.dp.trans w) lx ux,k v ly uy,k (r.eq.trans v) ly uy]

end
end ConjectureLab.Collatz.ClockLaw
