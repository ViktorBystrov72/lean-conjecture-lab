module

public import ConjectureLab.CollatzMismatchLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An integer carry test using the lengths alone
-/

@[expose] public section
namespace ConjectureLab.Collatz.Mismatch

open Filter Finset LeadTrit Real Periods RecordSteps
open Palindrome (rank residue ones)

noncomputable section

variable {x y t d s i j k m n p q u v r w : ℕ}

open ResidueBounds Rounding

def weight (x n : ℕ) := ∑ i ∈ range n, symbol x i
def places (x n : ℕ) := ∑ i ∈ range n, rank (symbol x i)

/-- The squared product of the normalized powers of two reaches three. -/
def Carry (x n : ℕ) : Prop := 3^(2*places x n+1) ≤ 2^(2*weight x n)

theorem gap_sum (x n : ℕ) :
    gap (weight x n) (places x n) = ∑ i ∈ range n, residue (symbol x i) := by
  unfold gap weight places
  rw [Nat.cast_sum,Nat.cast_sum,sum_mul,sum_mul,← sum_sub_distrib]
  rfl

theorem carry_iff : Carry x n ↔ log 3 ≤ 2*∑ i ∈ range n, residue (symbol x i) := by
  have e : Carry x n ↔ (3:ℝ)^(2*places x n+1) ≤ 2^(2*weight x n) := by
    unfold Carry
    norm_cast
  rw [e,← log_le_log_iff (by positivity) (by positivity),log_pow,log_pow,
    ← gap_sum,gap]
  push_cast
  constructor <;> intro l <;> linarith only [l]

theorem carry_repeat (a : 0 < x) (c : Carry x n) : ¬InjectiveOrbit x := by
  intro f
  have u := simple_bound a (t:=date x n) (fun i _ =>
    lt_of_lt_of_le (by decide : 1 < 16384) (miss_large a (Joint.escapes_miss a f) i))
    (Function.Injective.injOn f)
  linarith only [carry_iff.mp c,costs a n,u]

theorem carry_clear (a : 0 < x) (c : Carry x n) (g : ∀ i < n, symbol x i ≠ 5) :
    ¬ReachesOne step x := by
  intro f
  obtain ⟨t,d,h⟩ := Delays.exists_clock a f
  have l : date x n ≤ t := le_of_not_gt (fun e => (above a g t e).ne' h.path.1)
  have z : errorTerm (date x n) x ≤ errorTerm t x := error_mono a l
  linarith only [carry_iff.mp c,costs a n,z,first_bound h]

theorem escape_carry (a : 0 < x) : InjectiveOrbit x ↔ ∀ n, ¬Carry x n := by
  refine ⟨fun f n c => carry_repeat a c f,fun f => (escape_limit a).mpr ?_⟩
  apply lengths_large a
  apply summable_of_sum_range_le (c:=log 3/2)
  · exact fun i => (Palindrome.residue_bounds (symbol_pos a i)).1.le
  intro n
  have g := lt_of_not_ge (fun e => f n (carry_iff.mpr e))
  linarith only [g]

theorem cycle_iff (a : 0 < x) :
    ¬ReachesOne step x ∧ ¬InjectiveOrbit x ↔
      ∃ n, Carry x n ∧ ∀ i < n, symbol x i ≠ 5 := by
  constructor
  · rintro ⟨c,l⟩
    rw [escape_carry a] at l
    push Not at l
    obtain ⟨n,g⟩ := l
    exact ⟨n,g,fun i _ e => c ((hit_iff a).mpr ⟨i,e⟩)⟩
  rintro ⟨_,c,g⟩
  exact ⟨carry_clear a c g,carry_repeat a c⟩

end
end ConjectureLab.Collatz.Mismatch
