module

public import ConjectureLab.CollatzRouteTypical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponentially many fast words at every root
-/

@[expose] public section
namespace ConjectureLab.Collatz.Route

open Finset
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t : ℕ} {a : Bool} {w v : List Bool}

open Routing Real

variable {d r s z u D B T : ℕ}

theorem fast_words :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ x, 2^(n/165+2) ≤ (selected n x).card := by
  filter_upwards [selected_mass,Filter.eventually_ge_atTop 200000000000] with n g p
  intro x
  have e : (1/159363:ℝ)*2^(n/165+2) ≤ (selected n x).card * (1/159363:ℝ) := by
    apply (mul_le_mul_of_nonneg_right (g x) (by positivity : (0:ℝ) ≤ 2^(n/165+2))).trans
    rw [sum_mul,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun w hw => typical_mass w (mem_filter.mp hw).2.1 p
  rw [mul_comm] at e
  exact_mod_cast (le_of_mul_le_mul_right e (by norm_num : (0:ℝ) < 1/159363))

theorem odd_shift_lt (l : i < j) (o : x%2=1) (y : ℕ) : 2^i*x ≠ 2^j*y := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ j from l)
  rw [pow_add,pow_succ,mul_assoc (2^i),mul_assoc (2^i)]
  intro g
  have := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos i) g
  rw [mul_assoc 2] at this
  omega

theorem odd_unpad (a : x%2=1) (b : y%2=1) (e : 2^i*x=2^j*y) : x = y := by
  rcases lt_trichotomy i j with l|rfl|l
  · exact (odd_shift_lt l a _ e).elim
  · exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) e
  · exact (odd_shift_lt l b _ e.symm).elim

def padded (x k : ℕ) (w : Word n) := 2^(k-Routing.price w x)*endpt w x

theorem padded_injective (h : 0 < n) (x k : ℕ) :
    Function.Injective (padded (n := n) x k) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  intro w v e
  exact endpt_inj x (odd_unpad (endpt_odd w x) (endpt_odd v x) e)

theorem padded_path (a : ¬3 ∣ x) (w : Word n) (p : Routing.price w x ≤ k) :
    ¬3 ∣ padded x k w ∧ Partners.Path k n (padded x k w) x := by
  obtain ⟨u,q⟩ := word_path a w
  have g := q.pad (k-Routing.price w x)
  rw [Nat.sub_add_cancel p] at g
  exact ⟨Frontier.scale_unit u _,g⟩

end
end ConjectureLab.Collatz.Route
