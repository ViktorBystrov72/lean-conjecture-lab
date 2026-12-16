module

public import ConjectureLab.CollatzHalfScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prefixes covering the small odd inputs

Use the existing upper bound on the logarithmic correction, measured
in units of 1/(3H). The tail after the last input at most 2^120
has weight at most one, even if it occupies a whole lap.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns.Half

open Finset Real

variable {Y T : ℕ → ℕ} {i j a b n F k : ℕ}

structure Prefix (Y : ℕ → ℕ) (i a k : ℕ) : Prop where
  le : k ≤ a
  last : 0 < k → Y (i+(k-1)) ≤ 2^120
  tail : ∀ j < a, k ≤ j → 2^120 < Y (i+j)

theorem prefix_exists (Y : ℕ → ℕ) (i a : ℕ) : ∃ k, Prefix Y i a k := by
  let S := (range a).filter fun j => Y (i+j) ≤ 2^120
  by_cases h : S.Nonempty
  · let j := S.max' h
    obtain ⟨v,w⟩ := mem_filter.mp (show j ∈ S from max'_mem S h)
    refine ⟨j+1,mem_range.mp v,fun _ => w,?_⟩
    intro t l u
    by_contra! p
    exact (Nat.not_le_of_gt (show j < t from u)) (le_max' S t (mem_filter.mpr ⟨mem_range.mpr l,p⟩))
  refine ⟨0,Nat.zero_le _,by simp,?_⟩
  intro j l _
  by_contra! p
  exact h ⟨j,mem_filter.mpr ⟨mem_range.mpr l,p⟩⟩

/-- The last low input costs both an initial height and a drift of
at least seven bits per twelve transitions, up to a fixed allowance. -/
theorem Prefix.expense (v : Prefix Y i a k) (r : Run Y T) (s : Block T i j a) (p : 0 < k) :
    12*(Nat.log 2 (Y i)+a) + 7*k ≤ 12*base T i j a + 1500 := by
  have l := v.le
  have d := scale_growth r i (k-1)
  have m : Nat.log 2 (Y (i+(k-1))) ≤ 120 := by
    have t := Nat.log_mono_right (b:=2) (v.last p)
    rwa [Nat.log_pow (by decide)] at t
  have u := clock_tail r (show k-1 ≤ a by omega) i
  have w := clock_tail r (show k-1 ≤ a by omega) j
  rw [← s.same (k-1) (by omega)] at w
  unfold base
  omega

noncomputable def weight (Y : ℕ → ℕ) (i a : ℕ) : ℝ :=
  ∑ j ∈ range a, 3*2^71*charge (Y (i+j))

theorem weight_add (Y : ℕ → ℕ) (i a b : ℕ) :
    weight Y i (a+b) = weight Y i a + weight Y (i+a) b := by
  simp only [weight,sum_range_add,Nat.add_assoc]

theorem weight_eq (r : Run Y T) (i a : ℕ) :
    weight Y i a = 3*2^71*(log (Y (i+a)) - log (Y i) + Periods.gap (clock T i a) a) := by
  unfold weight
  rw [← mul_sum]
  congr 1
  induction a with
  | zero => simp [clock_zero,Periods.gap]
  | succ a ih =>
    have pos : 0 < Y (i+a+1) := by have := r.odd (i+a+1); omega
    have e : log (3*(Y (i+a):ℝ)+1) =
        digit T (i+a)*log 2 + log (Y (i+a+1)) := by
      have t := congrArg (fun x : ℕ => log x) (r.edge (i+a))
      change log (↑(3*Y (i+a)+1 : ℕ)) = log (↑(2^digit T (i+a)*Y (i+a+1) : ℕ)) at t
      push_cast at t
      rw [log_mul (by positivity) (by positivity),log_pow] at t
      exact t
    rw [sum_range_succ,ih,charge,e,clock_step r,← Nat.add_assoc i a 1]
    unfold Periods.gap
    push_cast
    ring

namespace Circuit

variable (c : Circuit Y T n F)
include c

theorem weight_upper (i a : ℕ) : weight Y i a ≤ 7222/10000*a + 185 := by
  let s := c.toRun.shift i
  have h : High (2^71) (Y (i+0)) (clock T i a+a) := fun t _ => c.toRun.high_shift c.high i t
  have u := h.upper le_rfl (s.follow a).2
  unfold clock at u
  rw [(s.follow a).1,Nat.add_zero] at u
  rw [weight_eq c.toRun]
  push_cast at u
  norm_num at u ⊢
  exact u

theorem required_weight (i : ℕ) : 6300000000 ≤ weight Y i (n+n) := by
  have u := (cost_box (t:=217976794617) (d:=137528045312) (i:=2) (j:=1) rfl rfl).1
  rw [weight_eq c.toRun,← Nat.add_assoc,c.values,sub_self,zero_add,c.total,
    show F+F+1 = 217976794617 by have := c.half; omega,
    show n+n = 137528045312 by have := c.length; omega]
  push_cast at u
  linarith only [u]

theorem tail_weight (v : ∀ t < a, 2^120 < Y (i+t)) (l : a ≤ n+n) :
    weight Y i a ≤ 1 := by
  have one (t : ℕ) (s : t ∈ range a) :
      3*(2:ℝ)^71*charge (Y (i+t)) ≤ 1/1000000000000 := by
    have z := v t (mem_range.mp s)
    have y : (2:ℝ)^120 ≤ Y (i+t) := by exact_mod_cast z.le
    obtain ⟨p,_,b⟩ := charge_bounds (x:=Y (i+t)) (by omega)
    linarith only [b,mul_le_mul_of_nonneg_right y p]
  have u := sum_le_sum one
  rw [sum_const,card_range,nsmul_eq_mul] at u
  have z : (a:ℝ) ≤ 137528045312 := by exact_mod_cast (show a ≤ 137528045312 by
    have := c.length
    omega)
  exact u.trans ((mul_le_mul_of_nonneg_right z (by norm_num : (0:ℝ) ≤ 1/1000000000000)).trans
    (by norm_num))

theorem prefix_weight (v : Prefix Y i a k) (l : a ≤ n+n) :
    weight Y i a ≤ 7222/10000*k + 186 := by
  have b : ∀ t < a-k, 2^120 < Y (i+k+t) := by
    intro t u
    rw [Nat.add_assoc]
    exact v.tail _ (by omega) (by omega)
  have t := c.tail_weight b (by omega)
  have s := weight_add Y i k (a-k)
  rw [Nat.add_sub_of_le v.le] at s
  linarith only [s,c.weight_upper i k,t]

/-- Four prefixes covering all low inputs must have this much length. -/
theorem cover {k₁ k₂ k₃ k₄ : ℕ} (ab : a+b = n)
    (v₁ : Prefix Y i a k₁) (v₂ : Prefix Y (i+a) b k₂)
    (v₃ : Prefix Y (i+n) a k₃) (v₄ : Prefix Y (i+n+a) b k₄) :
    8700000000 ≤ k₁+k₂+k₃+k₄ := by
  have s := c.required_weight i
  rw [weight_add,← ab,weight_add,weight_add Y (i+(a+b)),ab] at s
  have f := c.prefix_weight v₁ (by omega)
  have g := c.prefix_weight v₂ (by omega)
  have h := c.prefix_weight v₃ (by omega)
  have j := c.prefix_weight v₄ (by omega)
  have bound : (8700000000:ℝ) ≤ (k₁:ℝ)+k₂+k₃+k₄ := by linarith only [s,f,g,h,j]
  exact_mod_cast bound

end Circuit
end ConjectureLab.Collatz.Returns.Half
