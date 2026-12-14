module

public import ConjectureLab.CollatzCoalescenceScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The leading term for all consecutive windows in a sparse fibre
-/

@[expose] public section
namespace ConjectureLab.Collatz.Coalescence

open Partners

open Census

noncomputable section

variable {L h p k d y q : ℕ}

def normalized (L p k d y : ℕ) : ℝ :=
  2*3^(p+d-1)*((windows L k (p+d) y).card:ℝ) / k.choose d

def constant (L h p : ℕ) := 12*loss L h p + 408*(seeds L h p).card

theorem cast_error {a b m : ℕ} (h : Nat.dist a b ≤ m) :
    |(a:ℝ)-b| ≤ m := by
  have u : (a:ℝ) ≤ b+m := by exact_mod_cast (Nat.dist_tri_right' a b).trans (Nat.add_le_add_left h b)
  have v : (b:ℝ) ≤ a+m := by exact_mod_cast (Nat.dist_tri_right a b).trans (Nat.add_le_add_left h a)
  rw [abs_le]
  constructor <;> linarith only [u,v]

theorem diff (c : Cut L h p) (l : h ≤ k) (r : Range k d q) (u : ¬3 ∣ y) :
    |normalized L p k d y - (seeds L h p).card * relative k d y| ≤
      (loss L h p:ℝ)*(12*d/k) := by
  have e := cast_error (estimate c l r.pos y)
  push_cast at e
  rw [normalized,relative,← mul_div_assoc,← sub_div,abs_div,abs_of_pos r.choose_pos,
    div_le_iff₀ r.choose_pos,show p+d-1=d-1+p by have := r.pos; omega,pow_add]
  rw [show 2*(3^(d-1)*3^p)*((windows L k (p+d) y).card:ℝ) -
      (seeds L h p).card * (2*3^(d-1)*(size k d y:ℝ)) =
      (2*3^(d-1))*(3^p*((windows L k (p+d) y).card:ℝ) -
        (seeds L h p).card*size k d y) by ring,
    abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 2*3^(d-1))]
  refine (mul_le_mul_of_nonneg_left e (by positivity)).trans ?_
  rw [mul_left_comm,mul_assoc (loss L h p:ℝ)]
  exact mul_le_mul_of_nonneg_left (r.prev_upper u) (Nat.cast_nonneg _)

/-- The odd count is p+d. Only d occurs in the binomial coefficient.
The error bound is uniform in the unit target and the residual odd count. -/
theorem sparse_windows (c : Cut L h p) (l : h ≤ k) (r : Range k d q) (u : ¬3 ∣ y) :
    |normalized L p k d y - (seeds L h p).card| ≤ (constant L h p:ℝ)*d/k := by
  have g := mul_le_mul_of_nonneg_left
    (power_error r.pos u r.order r.time r.weight) (Nat.cast_nonneg (α:=ℝ) (seeds L h p).card)
  refine (abs_sub_le _ ((seeds L h p).card * relative k d y) _).trans ?_
  rw [← mul_sub_one,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (seeds L h p).card)]
  refine (add_le_add (diff c l r u) g).trans_eq ?_
  unfold constant
  push_cast
  ring

end

end ConjectureLab.Collatz.Coalescence
