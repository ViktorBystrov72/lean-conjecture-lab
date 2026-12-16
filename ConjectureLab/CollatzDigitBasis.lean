module

public import ConjectureLab.CollatzDigitMesh
public import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximating any prescribed translation of a residue pair
-/

@[expose] public section
namespace ConjectureLab.Collatz.ClockLaw
open Real LogTwoThree
noncomputable section

variable {p d q e n H i j m : ℕ}

theorem Pair.span (h : Pair p d q e) (a : 0 < m) (r u : ℕ) :
    ∃ i < m, ∃ j < m, i*p+j*q ≡ r [MOD m] ∧ i*d+j*e ≡ u [MOD m] := by
  let I := r*e+(m-1)*(u*q)
  let J := u*p+(m-1)*(r*d)
  have f : m=(m-1)+1 := by omega
  have x : I*p+J*q = r + m*(u*q*p+r*d*q) := by
    unfold I J
    have g := congrArg (fun x : ℕ => r*x) h.det
    have t := congrArg (fun x : ℕ => x*(u*q*p+r*d*q)) f
    nlinarith only [g,t]
  have y : I*d+J*e = u + m*(u*q*d+r*d*e) := by
    unfold I J
    have g := congrArg (fun x : ℕ => u*x) h.det
    have t := congrArg (fun x : ℕ => x*(u*q*d+r*d*e)) f
    nlinarith only [g,t]
  refine ⟨I%m,Nat.mod_lt _ a,J%m,Nat.mod_lt _ a,?_,?_⟩
  · apply (((Nat.mod_modEq I m).mul_right p).add ((Nat.mod_modEq J m).mul_right q)).trans
    rw [x]
    exact Nat.add_mul_mod_self_left _ _ _
  apply (((Nat.mod_modEq I m).mul_right d).add ((Nat.mod_modEq J m).mul_right e)).trans
  rw [y]
  exact Nat.add_mul_mod_self_left _ _ _

theorem Pair.error (h : Pair p d q e) (a : 0 < n)
    (l : n*|diff p d| ≤ 1) (r : n*|diff q e| ≤ 1) (f : i < m) (g : j < m) :
    |diff (i*p+j*q) (i*d+j*e)| ≤ (m:ℝ)/n := by
  rw [abs_of_pos h.left] at l
  rw [abs_of_neg h.right] at r
  have i₀ : (i:ℝ) ≤ m := by exact_mod_cast f.le
  have j₀ : (j:ℝ) ≤ m := by exact_mod_cast g.le
  have l₁ := mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) i)
  have r₁ := mul_le_mul_of_nonneg_left r (Nat.cast_nonneg (α:=ℝ) j)
  have l₂ := mul_nonneg (by positivity : (0:ℝ) ≤ i*n) h.left.le
  have r₂ := mul_nonpos_of_nonneg_of_nonpos (by positivity : (0:ℝ) ≤ j*n) h.right.le
  have t : diff (i*p+j*q) (i*d+j*e) = i*diff p d+j*diff q e := by
    unfold diff
    push_cast
    ring
  rw [t,le_div_iff₀ (by positivity),← abs_of_pos (by positivity : 0 < (n:ℝ)),
    ← abs_mul,abs_le]
  constructor <;> linarith only [i₀,j₀,l₁,r₁,l₂,r₂]

theorem translation (a : 0 < n) (b : Accuracy n H) (hm : 0 < m) (r u : ℕ) :
    ∃ p d : ℕ, p ≡ r [MOD m] ∧ d ≡ u [MOD m] ∧
      |diff p d| ≤ (m:ℝ)/n ∧ p+4*d ≤ 10*m*H := by
  obtain ⟨p,d,q,e,h,w,v,l,t⟩ := small_basis a b
  obtain ⟨i,f,j,g,x,y⟩ := h.span hm r u
  refine ⟨_,_,x,y,h.error a l t f g,?_⟩
  have u₁ := Nat.mul_le_mul f.le w
  have u₂ := Nat.mul_le_mul g.le v
  have u₃ := Nat.mul_le_mul f.le (h.dp.trans w)
  have u₄ := Nat.mul_le_mul g.le (h.eq.trans v)
  rw [mul_assoc 10]
  omega

/-- Global logarithm estimate in the project. -/
theorem global_accuracy (a : 0 < n) : Accuracy n (2*(2^83*(2*n))^14) := by
  refine ⟨by positivity,?_⟩
  intro p d hp l
  have t := improved hp d
  have u : (p:ℝ) ≤ 2*n := by exact_mod_cast l.le
  have w := pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left u (by positivity : (0:ℝ) ≤ 2^83)) 14
  push_cast
  linarith only [t,mul_le_mul_of_nonneg_right w (abs_nonneg (diff p d))]

/-- The second certificate gives a smaller bound on a large finite range. -/
theorem finite_accuracy (a : 0 < n) (top : n ≤ 2^2048) (cap : 1024*(2*n)^3 ≤ H^2) :
    Accuracy n H := by
  have p : 0 < H := Nat.pos_of_ne_zero fun f => by
    rw [f,zero_pow (by decide : 2 ≠ 0)] at cap
    exact not_le_of_gt (by positivity) cap
  refine ⟨p,?_⟩
  intro k d hk g
  have hi : k < 2^2049 := by
    rw [show 2049 = 2048+1 by rfl,pow_succ']
    exact g.trans_le (Nat.mul_le_mul_left _ top)
  have y := finite_bound hk hi d
  have w : 1024*(k:ℝ)^3 ≤ (H:ℝ)^2 := by
    exact_mod_cast (Nat.mul_le_mul_left 1024 (Nat.pow_le_pow_left g.le 3)).trans cap
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  rw [mul_pow]
  linarith only [y,mul_le_mul_of_nonneg_right w (sq_nonneg |diff k d|)]

end
end ConjectureLab.Collatz.ClockLaw
