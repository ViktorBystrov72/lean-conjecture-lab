module

public import ConjectureLab.CollatzDigitLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Keeping the input between one third and one under clock translations

Use floor(log base 3 of 2^p) odd operations for p divisions. The real
scale never leaves (1/3,1], and the integer floor passes naturally from
blocks of two to blocks of three.
-/

@[expose] public section
namespace ConjectureLab.Collatz.ClockLaw
open Finset
noncomputable section

variable {p q y z a i : ℕ}

def odds (p : ℕ) : ℕ := Nat.log 3 (2^p)

def source (p y : ℕ) : ℕ := y * 3^odds p / 2^p

theorem odds_zero : odds 0 = 0 := by simp [odds]

theorem source_zero (y : ℕ) : source 0 y = y := by simp [source,odds_zero]

theorem odds_low (p : ℕ) : 3^odds p ≤ 2^p :=
  Nat.pow_log_le_self 3 (Nat.two_pow_pos p).ne'

theorem odds_high (p : ℕ) : 2^p < 3*3^odds p := by
  rw [← pow_succ']
  exact Nat.lt_pow_succ_log_self (by decide : 1 < 3) _

theorem odds_mono (h : p ≤ q) : odds p ≤ odds q :=
  Nat.log_mono_right (Nat.pow_le_pow_right (by decide : 0 < 2) h)

theorem odds_growth (p : ℕ) : odds p + 1 ≤ odds (p+2) := by
  apply Nat.le_log_of_pow_le (by decide : 1 < 3)
  rw [pow_succ,pow_add]
  exact Nat.mul_le_mul (odds_low p) (by decide)

theorem odds_step (p : ℕ) : odds (p+1) = odds p ∨ odds (p+1) = odds p+1 := by
  have l : odds p ≤ odds (p+1) := odds_mono (Nat.le_succ p)
  have r : odds (p+1) < odds p + 2 := by
    apply Nat.log_lt_of_lt_pow (Nat.two_pow_pos _).ne'
    rw [pow_succ,pow_add]
    linarith only [odds_high p,show 0 ≤ 3^odds p from Nat.zero_le _]
  omega

theorem source_le (p y : ℕ) : source p y ≤ y := by
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    ((Nat.mul_le_mul_left y (odds_low p)).trans_lt
      (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self y) (Nat.two_pow_pos p))))

theorem source_down (h : odds (p+1) = odds p) (y : ℕ) :
    source (p+1) y = source p y / 2 := by
  rw [source,source,h,pow_succ,Nat.div_div_eq_div_mul]

theorem source_up (h : odds (p+1) = odds p+1) (y : ℕ) :
    source (p+1) y / 3 = source p y / 2 := by
  have eq : y*3^odds (p+1) = (y*3^odds p)*3 := by rw [h,pow_succ,mul_assoc]
  rw [source,source,eq,Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,pow_succ,
    Nat.mul_div_mul_right _ _ (by decide : 0 < 3)]

/-- A pair of adjacent zero-based source indices has at most six
preimages. Any two differ by strictly less than six. -/
theorem source_span (l : a ≤ source p z) (r : source p y < a+2) : y < z+6 := by
  have f : a*2^p ≤ z*3^odds p := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mp l
  have g : y*3^odds p < (a+2)*2^p := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mp r
  apply (Nat.mul_lt_mul_right (show 0 < 3^odds p by positivity)).mp
  linarith only [f,g,odds_high p]

def fiber (N a p : ℕ) : Finset ℕ :=
  (range N).filter fun y => a ≤ source p y ∧ source p y < a+2

theorem fiber_card (N a p : ℕ) : (fiber N a p).card ≤ 6 := by
  rw [← card_range 6]
  apply card_le_card_of_injOn (fun y => y%6)
  · exact fun y _ => mem_range.mpr (Nat.mod_lt _ (by decide))
  intro y h z g e
  obtain ⟨_,l,r⟩ := mem_filter.mp h
  obtain ⟨_,c,d⟩ := mem_filter.mp g
  have u := source_span l d
  have v := source_span c r
  change y%6 = z%6 at e
  omega

end
end ConjectureLab.Collatz.ClockLaw
