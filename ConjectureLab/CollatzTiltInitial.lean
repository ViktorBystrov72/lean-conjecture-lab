module

public import ConjectureLab.CollatzTiltIteration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Choosing the first binary extension in a prescribed residue class
-/

@[expose] public section
namespace ConjectureLab.Collatz.Tilt

open Finset Partners Real Synchronization
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W : ℕ}

def starts (t D x : ℕ) : Finset Row :=
  (range (D+1)).image (fun i => label t 0 (x+i))

theorem label_mem {D : ℕ} (t x : ℕ) (l : i ≤ D) : label t 0 (x+i) ∈ starts t D x :=
  mem_image.mpr ⟨i,mem_range.mpr (Nat.lt_succ_of_le l),rfl⟩

theorem starts_nonempty (t D x : ℕ) : (starts t D x).Nonempty :=
  ⟨_,label_mem t x (Nat.zero_le D)⟩

variable {D : ℕ}

theorem initial_bits (p : 0 < n) (u : b ≤ n) (l : r < 2^b) (v : D+1 ≤ 2^n) :
    ∃ x < 2^(100*(2*n)), x%2^b = r ∧ Good (2*n) D x := by
  have d : 2^b*(D+1) ≤ 2^(2*n) := by
    rw [two_mul,pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) u) v
  have e := part_bound (pick_le b r) le_rfl d
  have h : avg (100*(2*n)) (part (pick b r) (2*n) D) < 1 := by
    have w : (1:ℝ) < 2^(2*n) := one_lt_pow₀ (by norm_num) (by omega)
    exact lt_of_mul_lt_mul_left (by rw [mul_one]; exact e.trans_lt w) (by positivity)
  have k : b ≤ 100*(2*n) := by omega
  unfold part at h
  rw [pick_avg l k] at h
  obtain ⟨z,a,g⟩ := some_block _ h
  refine ⟨2^b*z+r,?_,by rw [Nat.mul_add_mod,Nat.mod_eq_of_lt l],?_⟩
  · simpa only [Nat.add_sub_of_le k] using append_lt a l
  by_contra f
  exact g.ne (yes f)

theorem starts_fit (q : x < 2^t) (v : D+1 ≤ 2^t) (l : 2*t+1 ≤ W) :
    Fits W (starts t D x) := by
  refine ⟨0,0,le_rfl,?_⟩
  intro P e
  obtain ⟨i,a,rfl⟩ := mem_image.mp e
  have b := mem_range.mp a
  have c := oddSteps_le t (x+i)
  have z := shortcut_block_lt (by omega : x+i < 2^t*2)
  have w : orbit shortcut t (x+i) ≤ 2^W := by
    refine z.le.trans ?_
    have m : 3^oddSteps t (x+i) ≤ (2^2)^t :=
      Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) _ |>.trans
        (Nat.pow_le_pow_right (by decide) c)
    refine (Nat.mul_le_mul_right _ m).trans ?_
    rw [← pow_mul,← pow_succ]
    exact Nat.pow_le_pow_right (by decide) l
  simp only [label,zero_add]
  refine ⟨Nat.zero_le _,by omega,?_,?_⟩ <;> simp only [residual,mul_zero,sub_zero]
  · exact Nat.cast_nonneg _
  exact_mod_cast w

end
end ConjectureLab.Collatz.Tilt
