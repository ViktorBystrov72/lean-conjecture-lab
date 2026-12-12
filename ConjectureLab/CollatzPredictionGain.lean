module

public import ConjectureLab.CollatzPredictionDecoder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Improving the score where the pulled-back prediction is flat

A nonnegative function with mean at least one on every digit block
defines a perturbation with zero block sum. On a flat block it supplies
a uniform score gain, less a charge for the value actually observed.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Routing
open Finset

noncomputable section

variable {n m k : ℕ} {p f : ℕ → ℝ} {B r : ℝ}

structure Rich (k m : ℕ) (B : ℝ) (f : ℕ → ℝ) : Prop where
  loc : Local (k+m) f
  lower : ∀ x, 0 ≤ f x
  upper : ∀ x, f x ≤ B
  full : ∀ x, (3:ℝ)^m ≤ cell k m f x

theorem Rich.pull (h : Rich k m B f) (hk : 3 ≤ k) (n : ℕ) :
    Rich (k+n) m B (walk n f) := by
  refine ⟨walk_local h.loc n hk,walk_nonneg h.lower n,fun x => ?_,fun x => ?_⟩
  · exact (walk_mono (g := fun _ => B) h.upper n x).trans_eq (walk_const _ _ _)
  · rw [walk_cell h.loc n x hk,← walk_const n ((3:ℝ)^m) x]
    exact walk_mono h.full n x

def tilt (k m : ℕ) (f : ℕ → ℝ) (x : ℕ) : ℝ :=
  cell k m f x / (3:ℝ)^m - f x

theorem Rich.tilt_lower (h : Rich k m B f) (x : ℕ) :
    1 - f x ≤ tilt k m f x := by
  unfold tilt
  exact sub_le_sub (by rw [le_div_iff₀ (by positivity),one_mul]; exact h.full x) le_rfl

theorem Rich.tilt_bound (h : Rich k m B f) (x : ℕ) : |tilt k m f x| ≤ B := by
  have high : cell k m f x ≤ B*(3:ℝ)^m := by
    apply le_trans (b := ∑ _ ∈ range (3^m), B)
    · exact sum_le_sum fun _ _ => h.upper _
    simp [mul_comm]
  have u := (div_le_iff₀ (by positivity : (0:ℝ) < 3^m)).mpr high
  rw [abs_le]
  have hlow := h.tilt_lower x
  unfold tilt at hlow ⊢
  constructor <;> linarith only [u,hlow,h.lower x,h.upper x]

theorem tilt_local (h : Local (k+m) f) : Local (k+m) (tilt k m f) := by
  have l := (cell_local h).weaken (show k ≤ k+m by omega)
  intro x i
  simp only [tilt,h x,l x]

def Fits (m : ℕ) (B r : ℝ) : Prop :=
  0 < r ∧ (3:ℝ)^m * (2*(4*3^m*r)*B + r^2*B^2) ≤ 1

theorem fits_exists (m : ℕ) (B : ℝ) : ∃ r, Fits m B r := by
  have cont : Continuous (fun t : ℝ => (3:ℝ)^m * (2*(4*3^m*t)*B + t^2*B^2)) :=
    continuous_const.mul (((continuous_const.mul (continuous_const.mul
      continuous_id)).mul continuous_const).add
      ((continuous_id.pow 2).mul continuous_const))
  have c := cont.tendsto 0
  have ev := c.eventually (gt_mem_nhds (a := (1:ℝ)) (by norm_num))
  obtain ⟨r,hr,lt⟩ := (Filter.Eventually.and
    (self_mem_nhdsWithin : ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Ioi 0), t ∈ Set.Ioi 0)
    (ev.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨r,hr,le_of_lt lt⟩

def improve (k m : ℕ) (r : ℝ) (p f : ℕ → ℝ) (x : ℕ) : ℝ :=
  p x + r^2 * flag k (4*3^m*r) p x * tilt k m f x

theorem improve_local (hp : Local (k+m) p) (hf : Local (k+m) f) (r : ℝ) :
    Local (k+m) (improve k m r p f) := by
  have l := (flag_local hp (4*3^m*r)).weaken (show k ≤ k+m by omega)
  intro x i
  simp only [improve,hp x,l x,tilt_local hf x]


private theorem energy (h : Rich k m B f)
    (fit : Fits m B r) (x : ℕ) (flat : Flat k (4*3^m*r) p x) :
    cell k m (fun y => (improve k m r p f y)^2) x ≤
      cell k m (fun y => (p y)^2) x + r^2 := by
  let C := 2*(4*3^m*r)*B + r^2*B^2
  have b (i : ℕ) :
      (improve k m r p f (x+3^k*i))^2 ≤ (p (x+3^k*i))^2 +
      2*p x*r^2*tilt k m f (x+3^k*i) + r^2*C := by
    let y := x+3^k*i
    have en : |p y - p x| ≤ 4*3^m*r := by simpa only [mul_zero,add_zero] using flat i 0
    have ab := h.tilt_bound y
    have prod : (p y - p x)*tilt k m f y ≤ (4*3^m*r)*B :=
      (le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_mul en ab (abs_nonneg _) ((abs_nonneg _).trans en))
    have sq : tilt k m f y ^ 2 ≤ B^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ab 2
    have t : (p y + r^2*tilt k m f y)^2 ≤ (p y)^2 + 2*p x*r^2*tilt k m f y + r^2*C := by
      unfold C
      linarith only [mul_le_mul_of_nonneg_left prod (sq_nonneg r),
        mul_le_mul_of_nonneg_left sq (show (0:ℝ) ≤ r^4 by positivity)]
    rw [improve,flag,ite_eq_left (flat.shift i),mul_one]
    exact t
  have s := sum_le_sum (s := range (3^m)) (fun i _ => b i)
  have tot : ∑ i ∈ range (3^m), tilt k m f (x+3^k*i) = 0 := cell_sum h.loc x
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,tot,mul_zero,add_zero,
    sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at s
  have le : (3:ℝ)^m*(r^2*C) ≤ r^2 := by
    rw [mul_left_comm]
    exact mul_le_of_le_one_right (sq_nonneg r) fit.2
  exact s.trans (add_le_add_right le _)

theorem improvement (hp : Local (k+m) p) (h : Rich k m B f)
    (fit : Fits m B r) (x : ℕ) :
    score k m p x + r^2 * flag k (4*3^m*r) p x - 2*r^2*f x ≤
      score k m (improve k m r p f) x := by
  by_cases flat : Flat k (4*3^m*r) p x
  · have high := energy h fit x flat
    rw [score,score,improve,flag,ite_eq_left flat]
    linarith only [high,mul_le_mul_of_nonneg_left (h.tilt_lower x) (sq_nonneg r)]
  · have eq (j : ℕ) : improve k m r p f (x+3^k*j) = p (x+3^k*j) := by
      rw [improve,flag_local hp _ x j,flag,ite_eq_right flat,mul_zero,zero_mul,add_zero]
    have e : improve k m r p f x = p x := by simpa using eq 0
    simp only [score,cell,e,eq,flag,ite_eq_right flat,mul_zero,add_zero]
    exact sub_le_self _ (mul_nonneg (by positivity) (h.lower x))

theorem pull_gain (hp : Local (k+m) p) (hk : 3 ≤ k) (h : Rich (k+n) m B f)
    (fit : Fits m B r) (x : ℕ) :
    walk n (score k m p) x + signal k m n r p x - 2*r^2*f x ≤
      score (k+n) m (improve (k+n) m r (walk n p) f) x := by
  have t := improvement (walk_local hp n hk) h fit x
  rw [score_pull hp hk] at t
  unfold signal
  linarith only [t]

end
end Routing
end ConjectureLab.Collatz
