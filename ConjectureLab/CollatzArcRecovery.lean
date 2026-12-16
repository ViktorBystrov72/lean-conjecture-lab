module

public import ConjectureLab.CollatzArcBound
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Localized recovery at all dyadic dilates

The coefficient n / 2^D is zero at nonarrivals. Test the coefficient
sequence against any complex kernel centered at 2^k x with bounded
absolute first moment. This part requires no estimate on stopping
times and no distributional hypothesis.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Arc

noncomputable section
open Partners Delays Filter

variable {x n k t d : ℕ}

def weight (x : ℕ) : ℝ := by
  classical
  exact if h : ∃ t d, Clock x t d then
      x / (2:ℝ)^(h.choose+h.choose_spec.choose) else 0

theorem weight_hit (c : Clock n t d) : weight n = n / (2:ℝ)^(t+d) := by
  have h : ∃ t d, Clock n t d := ⟨t,d,c⟩
  rw [weight,dite_eq_left h]
  obtain ⟨l,r⟩ := h.choose_spec.choose_spec.unique c
  rw [r,l]

theorem weight_miss (h : ¬∃ t d, Clock n t d) : weight n = 0 := by
  rw [weight,dite_eq_right h]

theorem weight_pos_iff : 0 < weight n ↔ ∃ t d, Clock n t d := by
  constructor
  · intro p
    by_contra h
    rw [weight_miss h] at p
    exact lt_irrefl _ p
  rintro ⟨t,d,c⟩
  rw [weight_hit c]
  have := c.pos
  positivity

theorem weight_nonneg (n : ℕ) : 0 ≤ weight n := by
  by_cases h : ∃ t d, Clock n t d
  · exact (weight_pos_iff.mpr h).le
  exact le_of_eq (weight_miss h).symm

theorem weight_scale (p : 0 < x) (k : ℕ) : weight (2^k*x) = weight x := by
  by_cases h : ∃ t d, Clock x t d
  · obtain ⟨t,d,c⟩ := h
    rw [weight_hit ((centered (k:=k) (t:=k+t) p).mpr ⟨t,c,rfl⟩),weight_hit c]
    push_cast
    rw [add_assoc,pow_add]
    field_simp
  rw [weight_miss h]
  apply weight_miss
  rintro ⟨t,d,c⟩
  obtain ⟨j,g,_⟩ := (centered p).mp c
  exact h ⟨j,d,g⟩

theorem weight_cap (c : Clock n t d) : weight n * 6^d ≤ 1 := by
  rw [weight_hit c,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have a : (n:ℝ)*3^d ≤ 2^t := by exact_mod_cast (ResidueBounds.integer_window c).1
  rw [one_mul,show (6:ℝ)=3*2 by norm_num,mul_pow,← mul_assoc,pow_add]
  gcongr

theorem weight_off (p : 0 < x) (ne : n ≠ 2^k*x) :
    weight n ≤ (2/(2:ℝ)^k)*gap n (2^k*x) := by
  by_cases h : ∃ t d, Clock n t d
  · obtain ⟨t,d,c⟩ := h
    have l : (2:ℝ)^k ≤ 2*6^d*gap n (2^k*x) := by
      exact_mod_cast (off_center p c ne).trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by decide : 4 ≤ 6) d)))
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    apply (mul_le_mul_of_nonneg_left l (weight_nonneg n)).trans
    calc
      _ = (weight n * 6^d)*(2*gap n (2^k*x)) := by ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) (weight_cap c)
  rw [weight_miss h]
  positivity

/-- Absolute first moment of a kernel about m. -/
def cost (m : ℕ) (u : ℕ → ℂ) (n : ℕ) : ℝ := ‖u n‖*gap n m

def readout (u : ℕ → ℂ) : ℂ := ∑' n, u n * (weight n : ℂ)

theorem estimate (p : 0 < x) {u : ℕ → ℂ} (atx : u (2^k*x) = 1)
    (s : Summable (cost (2^k*x) u)) :
    ‖readout u - (weight x : ℂ)‖ ≤ (2/(2:ℝ)^k)*∑' n, cost (2^k*x) u n := by
  let m := 2^k*x
  let a := (2:ℝ)/2^k
  let f (n : ℕ) := u n * (weight n : ℂ)
  let g (n : ℕ) := if n=m then (weight x : ℂ) else 0
  have bound (n : ℕ) : ‖f n-g n‖ ≤ a * cost m u n := by
    by_cases h : n=m
    · subst n
      simp [g,f,m,atx,weight_scale p,cost,gap]
    simp only [g,ite_eq_right h,sub_zero,f,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (weight_nonneg n)]
    calc
      _ ≤ ‖u n‖*(a*gap n m) :=
        mul_le_mul_of_nonneg_left (weight_off p h) (norm_nonneg _)
      _ = _ := by unfold cost; ring
  have sum := s.mul_left a
  have z : Summable (fun n => f n-g n) := Summable.of_norm_bounded sum bound
  have hg : HasSum g (weight x : ℂ) := by
    exact hasSum_ite_eq m (weight x : ℂ)
  have r : HasSum f ((∑' n, (f n-g n)) + (weight x : ℂ)) := by
    simpa only [sub_add_cancel] using z.hasSum.add hg
  rw [show readout u = _ from r.tsum_eq,add_sub_cancel_right,← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm z.norm).trans (z.norm.tsum_le_tsum bound sum)

theorem recover (p : 0 < x) (u : ℕ → ℕ → ℂ) (B : ℝ)
    (atx : ∀ k, u k (2^k*x) = 1)
    (s : ∀ k, Summable (cost (2^k*x) (u k)))
    (h : ∀ k, (∑' n, cost (2^k*x) (u k) n) ≤ B) :
    Tendsto (fun k => readout (u k)) atTop (nhds (weight x : ℂ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have t := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).const_div_atTop (2:ℝ)
  have v := t.mul_const B
  rw [zero_mul] at v
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds v
    (fun _ => norm_nonneg _)
    (fun k => (estimate p (atx k) (s k)).trans
      (mul_le_mul_of_nonneg_left (h k) (by positivity)))

end
end ConjectureLab.Collatz.Arc
