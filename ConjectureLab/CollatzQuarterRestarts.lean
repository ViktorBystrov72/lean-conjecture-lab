module

public import ConjectureLab.CollatzQuarterPacking
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Counting restarts over a complete binary residue system

An inspection schedule specifies the dates at which a large error is
reset. The estimate is for the actual parity words of all residues.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Quarter

open Finset

noncomputable section

variable {x i j k a : ℕ} {E H w : ℝ}

/-- The unreset additive error always has a positive increment before
multiplication by the new local slope. -/
def update (y : ℕ) (E : ℝ) : ℝ :=
  if y%2=0 then (E+1)/2 else 3*(E+1)/2

theorem update_nonneg (y : ℕ) (p : 0 ≤ E) : 0 ≤ update y E := by
  unfold update
  split <;> positivity

theorem update_eq (x i : ℕ) (C : ℝ) :
    (level x (i+1)-C)/weight x (i+1) =
      update (orbit shortcut i x) ((level x i-C)/weight x i) := by
  rw [(step x i).1]
  have h := weight_pos x i
  unfold update
  split
  next e =>
    have z : weight x (i+1) = 2*weight x i := by
      rw [weight,weight,(Balanced.Sparse.next_even e).1,pow_succ]
      ring
    rw [z]
    field_simp
    ring
  next e =>
    have z : weight x (i+1) = 2*weight x i/3 := by
      rw [weight,weight,(Balanced.Sparse.next_odd e).1,pow_succ,pow_succ]
      ring
    rw [z]
    field_simp
    ring

/-- Count of resets and error at the end of the prefix. -/
def inspect (H : ℝ) (test : Bool) (a : ℕ) (E : ℝ) : ℕ × ℝ :=
  if test = true ∧ H < E then (a+1,0) else (a,E)

def run (H : ℝ) (test : ℕ → Bool) (x : ℕ) : ℕ → ℕ × ℝ
  | 0 => (0,0)
  | i+1 => let p := run H test x i
           inspect H (test (i+1)) p.1 (update (orbit shortcut i x) p.2)

variable {test : ℕ → Bool}

theorem anchor (H : ℝ) (test : ℕ → Bool) (x i : ℕ) :
    ∃ b ≤ i, (run H test x i).2 = (level x i-level x b)/weight x i := by
  induction i with
  | zero => exact ⟨0,le_rfl,by simp [run]⟩
  | succ i ih =>
    obtain ⟨b,h,e⟩ := ih
    simp only [run,e,← update_eq,inspect]
    split
    · exact ⟨_,le_rfl,by simp⟩
    exact ⟨b,by omega,rfl⟩

theorem error_nonneg (H : ℝ) (test : ℕ → Bool) (x i : ℕ) :
    0 ≤ (run H test x i).2 := by
  obtain ⟨b,h,e⟩ := anchor H test x i
  rw [e]
  exact div_nonneg (sub_nonneg.mpr ((increasing x).monotone h)) (weight_pos _ _).le

theorem run_lift (H : ℝ) (test : ℕ → Bool) (x i z : ℕ) :
    run H test (2^i*z+x) i = run H test x i := by
  induction i generalizing z with
  | zero => rfl
  | succ i ih =>
    have e : (3^oddSteps i x * (2*z) + orbit shortcut i x) % 2 =
        orbit shortcut i x % 2 := by rw [mul_left_comm]; omega
    simp only [pow_succ,mul_assoc,run,ih,orbit_shortcut_affine,update,e]

def potential (w H : ℝ) (p : ℕ × ℝ) := (1+w*H)^p.1 * (1+w*p.2)

private theorem pay (h : 0 ≤ H) (p : 0 ≤ w) (flag : Bool) (a : ℕ) (E : ℝ) :
    potential w H (inspect H flag a E) ≤ (1+w*H)^a * (1+w*E) := by
  unfold inspect
  split
  next e =>
    simp only [potential,mul_zero,add_zero,mul_one,pow_succ]
    exact mul_le_mul_of_nonneg_left (by gcongr; exact e.2.le) (by positivity)
  exact le_rfl

theorem pair_pay (h : 0 ≤ H) (p : 0 ≤ w) (test : ℕ → Bool) (x i : ℕ) :
    potential w H (run H test x (i+1)) + potential w H (run H test (2^i+x) (i+1)) ≤
      2*(1+w)*potential w H (run H test x i) := by
  have lift : run H test (2^i+x) i = run H test x i := by simpa using run_lift H test x i 1
  have eq : orbit shortcut i (2^i+x) = 3^oddSteps i x + orbit shortcut i x := by
    simpa using orbit_shortcut_affine i 1 x
  have odd : 3^oddSteps i x % 2 = 1 := by rw [Nat.pow_mod]; simp
  simp only [run,lift,eq]
  apply le_trans (add_le_add (pay h p _ _ _) (pay h p _ _ _))
  have price : 0 ≤ (1+w*H)^(run H test x i).1 * w^2 * (run H test x i).2 :=
    mul_nonneg (by positivity) (error_nonneg _ _ _ _)
  unfold update potential
  split <;> split <;> first | omega | linarith only [price]

theorem residue_bound (h : 0 ≤ H) (p : 0 ≤ w) (test : ℕ → Bool) (k : ℕ) :
    ∑ x ∈ range (2^k), potential w H (run H test x k) ≤ (2*(1+w))^k := by
  induction k with
  | zero => simp [potential,run]
  | succ k ih =>
    rw [pow_succ,mul_two,sum_range_add,← sum_add_distrib,pow_succ']
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (by positivity))
    rw [mul_sum]
    exact sum_le_sum fun x _ => pair_pay h p test x k

theorem exponential (h : 0 ≤ H) (p : 0 ≤ w) (test : ℕ → Bool) (k : ℕ) :
    ∑ x ∈ range (2^k), (1+w*H)^(run H test x k).1 ≤ (2:ℝ)^k*(1+w)^k := by
  rw [← mul_pow]
  refine le_trans (sum_le_sum fun x _ => ?_) (residue_bound h p test k)
  exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right
    (mul_nonneg p (error_nonneg _ _ _ _)))

end
end ConjectureLab.Collatz.Quarter
