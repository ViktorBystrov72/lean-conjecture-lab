module

public import ConjectureLab.CollatzJointTernary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A ternary condition for escape and a finite certificate of a repeat
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Joint

noncomputable section

open Finset Filter Savings InverseMass Real ResidueBounds

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

open Delays

theorem escapes_miss (p : 0 < x) (e : InjectiveOrbit x) : ¬ReachesOne step x := by
  intro reached
  obtain ⟨t,d,c⟩ := exists_clock p reached
  exact ((escaped_iff p).mp e d).ne (clock_fixed c).symm

theorem read_escape (p : 0 < x) (e : InjectiveOrbit x) (j : ℕ) :
    update x j = j + Nat.log 3 (2*endpoint x j) :=
  read_high p (fun i _ => miss_large p (escapes_miss p e) i) (Function.Injective.injOn e)

theorem count_floor (p : 0 < x) (e : InjectiveOrbit x) (j : ℕ) : j+9 ≤ update x j := by
  have b : 16384 ≤ endpoint x j := miss_large p (escapes_miss p e) _
  rw [read_escape p e]
  apply Nat.add_le_add_left
  exact (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by norm_num; omega)

/-- The equality can be imposed without any separate growth assumption.
In the reverse direction an update below the diagonal must exist on a repeated orbit. -/
theorem escape_reading (p : 0 < x) :
    InjectiveOrbit x ↔ ∀ j, update x j = j + Nat.log 3 (2*endpoint x j) := by
  refine ⟨read_escape p,fun h => ?_⟩
  by_contra e
  obtain ⟨i,k,u,w⟩ := (repeated_iff_cycle x).mp e
  have l := Peaks.loop_lt (shortcut_positive p i) u w
  have z := tendsto_pow_atTop_nhds_zero_of_lt_one (Peaks.slope_pos _ _).le l
  have a := (z.const_mul (Peaks.slope i x)).mul_const ((3:ℝ)*x)
  rw [mul_zero,zero_mul] at a
  obtain ⟨r,g⟩ := (a.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))).exists
  let t := i+k*r
  have f : Peaks.slope t x * (3*(x:ℝ)) < 1 := by
    rw [show t=i+k*r by rfl,Peaks.slope_add,per_lap w]
    exact g
  have b : slot x (oddSteps t x+1) ≤ t := by
    rw [slot_le,pow_succ,← mul_assoc]
    rw [Peaks.slope,InverseMass.gain,div_mul_eq_mul_div,div_lt_iff₀ (by positivity),
      one_mul,mul_comm 3,← mul_assoc,mul_comm _ (x:ℝ)] at f
    exact_mod_cast f.le
  have q : update x (oddSteps t x+1) ≤ oddSteps t x := oddSteps_mono b x
  rw [h] at q
  omega

theorem escape_margin (p : 0 < x) :
    InjectiveOrbit x ↔ ∀ j, j+9 ≤ update x j :=
  ⟨count_floor p,fun h => (escaped_iff p).mpr (fun j => by have := h j; omega)⟩

theorem failure_forces_repeat (p : 0 < x)
    (h : ∀ i < slot x j, 16384 ≤ orbit shortcut i x)
    (r : update x j ≠ j + Nat.log 3 (2*endpoint x j)) :
    ∃ i k, i < k ∧ k < slot x j ∧ orbit shortcut i x = orbit shortcut k x := by
  by_contra! m
  apply r (read_high p h _)
  intro i hi k hk g
  rcases lt_trichotomy i k with l|l|l
  · exact (m i k l (mem_range.mp hk) g).elim
  · exact l
  exact (m k i l (mem_range.mp hi) g.symm).elim

end
end Joint
end ConjectureLab.Collatz
