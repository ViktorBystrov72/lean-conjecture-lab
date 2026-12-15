module

public import ConjectureLab.CollatzDualFamily
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fast synchronization preserves the whole infinite sequence of readings
-/

@[expose] public section
namespace ConjectureLab.Collatz.BinaryReadings

open Filter Finset LeadTrit Partners Real Periods
open Palindrome (rank residue ones ones_step ones_add ones_sum)

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c : ℕ}

theorem shared_grid (p : 0 < x) (q : 0 < y) (h : Meet s x y) (j : ℕ) :
    orbit grow j x / 2^s = orbit grow j y / 2^s := by
  rcases le_total j (oddSteps s x) with l|l
  · rw [grid p l,grid q (l.trans_eq h.2),h.1,h.2]
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [grow_add,grow_add _ _ y,restore,h.2,restore,h.1]

def portion (x a : ℕ) := 16 * orbit grow (a-2) x / 3^(2-a)

theorem quotient (x a s : ℕ) :
    portion x a / 2^(s+4) = orbit grow (a-2) x / 2^s / 3^(2-a) := by
  rw [portion,Nat.div_div_eq_div_mul,mul_comm (3^(2-a)),pow_add,
    show 2^s*2^4=16*2^s by norm_num; omega,← Nat.div_div_eq_div_mul,
    Nat.mul_div_mul_left _ _ (by decide)]

theorem exists_bits (h : 9*2^s ≤ x) (a : ℕ) : 2^(s+4) ≤ portion x a := by
  have l := (Nat.le_mul_of_pos_left x (by positivity : 0 < 3^(a-2))).trans (grow_lower x (a-2))
  have g := Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.sub_le 2 a)
  rw [portion,Nat.le_div_iff_mul_le (by positivity),pow_add]
  exact (Nat.mul_le_mul_left _ g).trans (by norm_num; omega)

theorem agree (h : Meet s x y) (l : 9*2^s ≤ x) : reading x = reading y := by
  have p : 0 < x := lt_of_lt_of_le (by positivity) l
  have b : 9*2^s ≤ y := by
    rw [← Nat.le_div_iff_mul_le (by positivity),(shortcut_digit_split s y).2.2,
      ← h.1,← h.2,← (shortcut_digit_split s x).2.2,Nat.le_div_iff_mul_le (by positivity)]
    exact l
  have q : 0 < y := lt_of_lt_of_le (by positivity) b
  funext a
  have e : portion x a / 2^(s+4) = portion y a / 2^(s+4) := by
    rw [quotient,quotient,shared_grid p q h]
  have u := congrArg (Nat.log 2) e
  rw [Nat.log_div_base_pow,Nat.log_div_base_pow] at u
  have w (v : ℕ) (g : 9*2^s ≤ v) : s+4 ≤ Nat.log 2 (portion v a) :=
    (Nat.le_log_iff_pow_le (by decide) (Nat.ne_of_gt
      (lt_of_lt_of_le (by positivity) (exists_bits g a)))).mpr (exists_bits g a)
  have := w x l
  have := w y b
  change Nat.log 2 (portion x a)=Nat.log 2 (portion y a)
  omega

end
end ConjectureLab.Collatz.BinaryReadings
