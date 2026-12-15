module

public import ConjectureLab.CollatzSpectrumSingleton
public import ConjectureLab.CollatzQueryLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparing the mass of two adjacent rows
-/

@[expose] public section
namespace ConjectureLab.Collatz.Spectrum

open Finset Filter Partners Frontier Savings
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


open Census

theorem compare_size (p : 0 < d) (u : ¬3 ∣ w) :
    ∀ᶠ k in atTop, 3*k.choose d ≤ 4*(2*3^(d-1)*size k d w) ∧
                  4*(2*3^(d-1)*size k d w) ≤ 5*k.choose d := by
  filter_upwards [uniform_limit (q := 2) (ε := 1/4) (by decide) (by norm_num),
    eventually_ge_atTop (d^2),eventually_ge_atTop d] with k f l g
  have b := f d w p (by simpa) u
  have t : (0:ℝ) < k.choose d := by exact_mod_cast Nat.choose_pos g
  rw [relative,abs_lt,lt_sub_iff_add_lt,sub_lt_iff_lt_add,lt_div_iff₀ t,div_lt_iff₀ t] at b
  have i : (3:ℝ)*k.choose d ≤ 4*(2*3^(d-1)*(size k d w:ℝ)) ∧
      4*(2*3^(d-1)*(size k d w:ℝ)) ≤ 5*k.choose d := by
    constructor <;> linarith only [b.1,b.2]
  exact_mod_cast i

theorem next_choose (k d : ℕ) : k.choose (d+1) ≤ (k+1)*k.choose d := by
  rw [Nat.add_one_mul_choose_eq]
  exact (Nat.choose_le_succ _ _).trans (Nat.le_mul_of_pos_right _ (by omega))

theorem adjacent (p : 0 < d) (u : ¬3 ∣ w) (v : ¬3 ∣ z) :
    ∀ᶠ k in atTop, 4*size k (d+1) w ≤ 3*(k+1)*size k d z := by
  filter_upwards [compare_size (Nat.succ_pos d) u,compare_size p v] with k a b
  have c := a.2.trans (Nat.mul_le_mul_left 5 (next_choose k d))
  rw [Nat.succ_sub_one,show 3^d=3^(d-1)*3 by rw [← pow_succ,Nat.sub_add_cancel p]] at c
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2*3^(d-1))
  linarith only [c,Nat.mul_le_mul_left (k+1) b.1,Nat.zero_le ((k+1)*k.choose d)]

theorem adjacent_local (pn : 0 < n) (u : ¬3 ∣ w) :
    ∀ᶠ k in atTop, 4*size k (degree n+1) w ≤ 3*(k+1)*(count n n k+1) := by
  rcases Nat.eq_zero_or_pos (degree n) with e|p
  · rw [e]
    exact Eventually.of_forall fun k => by
      have h := (one u k).2
      nlinarith
  obtain ⟨z,a⟩ := (local_top pn).resolve_left p.ne'
  filter_upwards [adjacent p u ((mem_row.mp a).2.2 p),row_fibre a] with k b c
  exact b.trans (Nat.mul_le_mul_left _ ((card_le_card (c k)).trans (Nat.le_succ _)))

end
end ConjectureLab.Collatz.Spectrum
