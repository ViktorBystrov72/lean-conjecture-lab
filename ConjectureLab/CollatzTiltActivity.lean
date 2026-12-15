module

public import ConjectureLab.CollatzTiltRescue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An exponential weight bounds active steps even under a slight bias
-/

@[expose] public section
namespace ConjectureLab.Collatz.Tilt

open Finset Partners Real Synchronization
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W : ℕ}

def decay (g : ℕ) : ℝ := (199/200:ℝ)^g
def gauge (P : Duo) := decay P.see.gap
def motion (P : Duo) := if P.see.mixed then gauge P else 0
def returns (P : Duo) := home P.see

theorem gauge_pos (P : Duo) : 0 < gauge P := by unfold gauge decay; positivity
theorem gauge_le (P : Duo) : gauge P ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)
theorem returns_nonneg (P : Duo) : 0 ≤ returns P := home_nonneg _

theorem motion_nonneg (P : Duo) : 0 ≤ motion P := by
  unfold motion
  split
  · exact (gauge_pos _).le
  exact le_rfl

theorem mixed_return {P : Duo} (h : P.see.mixed) (z : P.see.gap = 0) : returns P = 1 :=
  yes ⟨z,fun e => h (congrArg (·%2) e)⟩

theorem decay_step (k : ℕ) :
    decay (k+1) * (1+1/100000) ≤
      (1-1/1000000) * ((decay (k+2)+decay k)/2) := by
  simp only [decay,pow_succ]
  linarith only [show 0 < (199/200:ℝ)^k by positivity]

variable (θ : Bias) (P : Duo)

theorem mix_lower (R : Row) {x y : ℝ} (a : 0 ≤ x) (b : 0 ≤ y) :
    (1-1/1000000)*((x+y)/2) ≤ mix θ R x y := by
  have e (i : ℕ) : (1-1/1000000)/2 ≤ vote θ R i := by
    unfold vote
    split <;> linarith [θ.small,θ.pos]
  exact le_trans (by ring_nf; exact le_rfl)
    (add_le_add (mul_le_mul_of_nonneg_right (e 0) a) (mul_le_mul_of_nonneg_right (e 1) b))

theorem gauge_step :
    gauge P + motion P/100000 ≤ advance θ gauge P + 2*returns P := by
  have f := mix_lower θ P.ref (gauge_pos (P.next 0)).le (gauge_pos (P.next 1)).le
  rw [advance]
  by_cases h : P.see.mixed
  · rw [motion,ite_eq_left h]
    rcases Nat.eq_zero_or_pos P.see.gap with e|e
    · rw [mixed_return h e]
      linarith only [gauge_le P,f,gauge_pos (P.next 0),gauge_pos (P.next 1)]
    obtain ⟨k,q⟩ := Nat.exists_eq_succ_of_ne_zero e.ne'
    refine le_add_of_le_of_nonneg (le_trans ?_ f) (by linarith [returns_nonneg P])
    simp only [gauge,next_gap]
    rcases two_gaps h e with ⟨u,v⟩|⟨u,v⟩ <;>
      rw [u,v,q,Nat.succ_sub_one] <;> linarith only [decay_step k]
  rw [motion,ite_eq_right h]
  have g (i : ℕ) (a : (P.see.child i).gap=P.see.gap) : gauge (P.next i)=gauge P :=
    congrArg decay ((next_gap P i).trans a)
  rw [g 0 (same_gap h).1,g 1 (same_gap h).2,mix_same]
  linarith [returns_nonneg P]

theorem motion_sum (t : ℕ) :
    visitSum θ t P motion ≤ 200000*(visitSum θ t P returns+1) := by
  have v := (visitSum θ t P).mono (fun Q => gauge_step θ Q)
  simp only [div_eq_mul_inv,mul_comm _ (100000:ℝ)⁻¹,Mass.plus,Mass.scale] at v
  have g := (mean θ t P).mono (g := fun _ => 1) (fun Q => gauge_le Q)
  rw [mean_const] at g
  linarith only [v,g,telescope θ P gauge t,gauge_pos P]

end
end ConjectureLab.Collatz.Tilt
