module

public import ConjectureLab.CollatzDigitScale
public import ConjectureLab.CollatzLinearRouteWindows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Placing a block of preimages in a prefix interval
-/

@[expose] public section
namespace ConjectureLab.Collatz.Digit
open Real Route
noncomputable section

variable {P B m z d t k y : ℕ}

/-- The preimages will lie just below this rational center. -/
def Center (P B k t d z : ℕ) : Prop :=
  (2*P+1)*3^d*B^k < 2*(2^t*z) ∧ 2^t*z < (P+1)*3^d*B^k

private theorem center_real (hz : 0 < z) (hb : 1 < B)
    (l : log (2*(P:ℝ)+1)-log 2+k*log B < log z+t*log 2-d*log 3)
    (u : log z+t*log 2-d*log 3 < log ((P:ℝ)+1)+k*log B) :
    Center P B k t d z := by
  have b : 0 < (B:ℝ) := by exact_mod_cast (show 0 < B by omega)
  have x : 0 < (z:ℝ) := by exact_mod_cast hz
  constructor
  · suffices (2*(P:ℝ)+1)*3^d*(B:ℝ)^k < 2*(2^t*(z:ℝ)) by exact_mod_cast this
    apply (log_lt_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow,log_pow,log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_pow]
    linarith only [l]
  suffices 2^t*(z:ℝ) < ((P:ℝ)+1)*3^d*(B:ℝ)^k by exact_mod_cast this
  apply (log_lt_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_pow,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow]
  linarith only [u]

theorem centers (hm : 0 < m) (hb : 1 < B) (P D L : ℕ) :
    ∃ K : ℕ, ∀ z > 0, ∀ r < m, ∀ s < m, ∃ t d k : ℕ,
      D ≤ d ∧ 2*d+L ≤ t ∧ t+d ≤ K ∧ t%m = r ∧ d%m = s ∧ Center P B k t d z := by
  have a : 0 < log B := log_pos (by exact_mod_cast hb)
  have b : log (2*(P:ℝ)+1)-log 2 < log ((P:ℝ)+1) := by
    rw [sub_lt_iff_lt_add,← log_mul (by positivity) (by positivity)]
    exact log_lt_log (by positivity) (by linarith)
  obtain ⟨K,f⟩ := clocks hm a b D L
  refine ⟨K,?_⟩
  intro z hz r hr s hs
  obtain ⟨t,d,k,e,g,w,o,p,l,u⟩ :=
    f (log z) (log_nonneg (by exact_mod_cast hz : (1:ℝ) ≤ z)) r hr s hs
  exact ⟨t,d,k,e,g,w,o,p,center_real hz hb l u⟩

/-- A uniform slack in t makes the additive routing error smaller than
the unused half of the prefix interval. -/
theorem Center.locate (h : Center P B k t d z) (hz : 0 < z)
    (l : 2*d+2*(P+1) ≤ t) (u : Window d t z y) :
    P*B^k ≤ y ∧ y < (P+1)*B^k := by
  have g : precision d + 2*(P+1) ≤ t := by unfold precision Routing.clock; omega
  have o := Nat.pow_le_pow_right (by decide : 0 < 2) g
  rw [pow_add] at o
  have b : 2^precision d * (2*(P+1)) ≤ 2^t*z :=
    (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le).trans
      (o.trans (Nat.le_mul_of_pos_right _ hz))
  have e : 2*2^precision d < 3^d*B^k := by
    apply Nat.lt_of_mul_lt_mul_left (a:=P+1)
    linarith only [b,h.2]
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < 3^d by positivity)
    linarith only [e,h.1,u.2]
  apply Nat.lt_of_mul_lt_mul_left (a:=3^d)
  linarith only [u.1,h.2]

end
end ConjectureLab.Collatz.Digit
