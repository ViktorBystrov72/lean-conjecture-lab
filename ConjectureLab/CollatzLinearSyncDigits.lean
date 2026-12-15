module

public import ConjectureLab.CollatzLinearSyncWindows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Agreement of leading digits on two infinite sequences
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearSync

open Finset Partners Real Synchronization Tilt
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W D J M : ℕ}

/-- On the ternary side, discard the odd count and k more trits through
the meeting time. Later states are identical. On the binary side,
discard exactly t bits at every index. -/
def Readings (t h k x D : ℕ) : Prop :=
  Together t D x ∧ ∀ i ≤ D,
    (∀ j, LeadTrit.bit (orbit shortcut j x) = LeadTrit.bit (orbit shortcut j (x+i))) ∧
    (∀ j, 2^h ≤ orbit grow j x / 2^t ∧
      orbit grow j x / 2^t = orbit grow j (x+i) / 2^t) ∧
    (∀ j ≤ t, 3^h ≤ orbit shortcut j x / 3^(oddSteps j x+k) ∧
      orbit shortcut j x / 3^(oddSteps j x+k) =
        orbit shortcut j (x+i) / 3^(oddSteps j (x+i)+k)) ∧
    ∀ j ≥ t, orbit shortcut j x = orbit shortcut j (x+i)

theorem ternary_grid (e : x / 3^k = a) (j : ℕ) :
    orbit shortcut j x / 3^(oddSteps j x+k) = a / 2^j := by
  rw [pow_add,← Nat.div_div_eq_div_mul,← (shortcut_digit_split j x).2.2,
    Nat.div_div_eq_div_mul,mul_comm,← Nat.div_div_eq_div_mul,e]

theorem readings (f : Fusion.Run t x D) (p : 9 ≤ 3^k)
    (l : 3^H*2^t ≤ a) (w : ∀ i ≤ D, (x+i)/3^k = a) : Readings t H k x D := by
  have e : x/3^k = a := by simpa using w 0 (Nat.zero_le _)
  have u := (Nat.le_div_iff_mul_le (by positivity : 0 < 3^k)).mp e.ge
  have g : 2^t ≤ a := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 3^H)).trans l
  have m : 9*2^t ≤ x := by rw [mul_comm]; exact (Nat.mul_le_mul g p).trans u
  have b : 2^H*2^t ≤ x := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
    (by decide : 2 ≤ 3) H)).trans (l.trans (e.ge.trans (Nat.div_le_self _ _)))
  have v : 0 < x := lt_of_lt_of_le (by positivity) m
  refine ⟨together f m,fun i hi => ?_⟩
  have later (j : ℕ) (h : t ≤ j) : orbit shortcut j x = orbit shortcut j (x+i) := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    exact ((f i hi).advance d).1
  refine ⟨fun j => ?_,fun j => ⟨?_,BinaryReadings.shared_grid v (by omega) (f i hi) j⟩,
    fun j hj => ?_,later⟩
  · rcases le_total t j with h|h
    · rw [later j h]
    have c := (Nat.pow_le_pow_right (by decide) h).trans g
    rw [LeadTrit.cylinder e c,LeadTrit.cylinder (w i hi) c]
  · rw [Nat.le_div_iff_mul_le (by positivity)]
    exact b.trans ((Nat.le_mul_of_pos_left _ (by positivity : 0 < 3^j)).trans (grow_lower _ _))
  rw [ternary_grid e,ternary_grid (w i hi),Nat.le_div_iff_mul_le (by positivity)]
  exact ⟨(Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hj)).trans l,rfl⟩

end
end ConjectureLab.Collatz.LinearSync
