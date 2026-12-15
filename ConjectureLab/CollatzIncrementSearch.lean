module

public import ConjectureLab.CollatzIncrementPrune
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An exact inverse search with a cutoff at each node
-/

@[expose] public section
namespace ConjectureLab.Collatz.Increments

open Finset Filter Partners Frontier Savings Spectrum DyadicMin
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

/-- k limits the total number of shortcuts. The second branch
undoes the last odd shortcut when it exists. -/
def scan : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | _, 0, z, a, b => decide (a ≤ b*z)
  | 0, _+1, _, _, _ => true
  | k+1, d+1, z, a, b =>
    if z%3 = 0 ∨ skip (d+1) z a b then true
    else scan k (d+1) (2*z) (2*a) b &&
      (if z%3 = 2 then scan k d (Census.parent z) (2*a) b else true)

theorem lower_zero : Lower k 0 z a b ↔ a ≤ b*z := by
  constructor
  · exact fun h => by simpa using h (t:=0) (x:=z) (Nat.zero_le _) ⟨rfl,rfl⟩
  intro h t x _ p
  have e : x = 2^t*z := image_of_path p
  rw [e,mul_left_comm b]
  exact Nat.mul_le_mul_left _ h

theorem scan_iff : scan k d z a b = true ↔ Lower k d z a b := by
  induction k generalizing d z a with
  | zero =>
    cases d with
    | zero => rw [scan,decide_eq_true_eq,lower_zero]
    | succ d =>
      simp only [scan,true_iff]
      intro t x l p
      have := p.2.symm.trans_le (oddSteps_le t x)
      omega
  | succ k ih =>
    cases d with
    | zero => rw [scan,decide_eq_true_eq,lower_zero]
    | succ d =>
      rw [scan]
      split
      next e =>
        simp only [true_iff]
        rcases e with r|f
        · exact fun _ _ _ p => (Census.unit_of_mem (Census.mem.mpr p)
            (Nat.dvd_of_mod_eq_zero r)).elim
        exact skip_lower f _
      rw [lower_succ,Bool.and_eq_true,ih]
      by_cases u : z%3 = 2 <;> simp [u,ih]

/-- At an odd target the optimum itself uses at most 4d shortcuts. -/
theorem retain_test (p : Path t d x z) (o : ¬2 ∣ x) (u : ¬2 ∣ z) :
    scan (4*d) d z x (2^t) = true ↔ ¬Drop d x := by
  have r : Read d x t z := ⟨image_of_path p,u⟩
  rw [scan_iff,← optimal_iff o r]
  refine ⟨fun h => ⟨o,p,?_⟩,fun h _ _ _ q => h.least q⟩
  intro s y q
  rcases Nat.eq_zero_or_pos d with eq|l
  · subst d
    have a : x = 2^t*z := image_of_path p
    have b : y = 2^s*z := image_of_path q
    rw [a,b,mul_left_comm]
  obtain ⟨i,w,g⟩ := exists_odd (r.unit (by omega) l) u d
  have c := Nat.mul_le_mul_left (2^s) (h (g.time u).2 g.path)
  have e := Nat.mul_le_mul_left (2^t) (g.least q)
  exact Nat.le_of_mul_le_mul_left (by linarith only [c,e]) (Nat.two_pow_pos i)

end
end ConjectureLab.Collatz.Increments
