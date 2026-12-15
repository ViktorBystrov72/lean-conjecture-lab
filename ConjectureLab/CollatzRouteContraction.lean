module

public import ConjectureLab.CollatzRouteLocation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Charging adjacent Fourier factors for all nonzero carries
-/

@[expose] public section
namespace ConjectureLab.Collatz.Route

open Finset
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t : ℕ} {a : Bool} {w v : List Bool}

open Real

open Mixing
open scoped ComplexConjugate

def Penalty (a : Rates) : Prop :=
  ∀ n x c, 0 < n → carry n x c ≠ 0 →
    amplitude n x * amplitude (n-1) (parent n x c) ≤ a.r^2

theorem penalty : ∃ a : Rates, Penalty a := by
  obtain ⟨r,h,l,u⟩ := away
  obtain ⟨a,e⟩ := rates h l
  have b (n x : ℕ) (p : location n x ∈ arc) : amplitude n x ≤ r^2 := by
    apply (tone_pair (point_norm _ _)).trans
    rw [point_cube]
    exact u _ p
  refine ⟨a,?_⟩
  intro n x c pn ne
  rw [e]
  rcases carry_arc pn ne with s|s
  · exact (mul_le_of_le_one_right (amp_low _ _) (amp_high _ _)).trans (b _ _ s)
  exact (mul_le_of_le_one_left (amp_low _ _) (amp_high _ _)).trans (b _ _ s)

def product (n x : ℕ) : List Bool → ℝ
  | [] => 1
  | c :: w => amplitude n x * product (n-1) (parent n x c) w

theorem product_low (n x : ℕ) (w : List Bool) : 0 ≤ product n x w := by
  induction w generalizing n x with
  | nil => exact zero_le_one
  | cons c w ih => exact mul_nonneg (amp_low _ _) (ih _ _)

variable {A : Rates}

theorem Penalty.edge (u : Penalty A) (p : 0 < n) (x : ℕ) (c : Bool) :
    amplitude n x * amplitude (n-1) (parent n x c) ≤
      (A.r^(if carry n x c = 0 then 0 else 1 : ℕ))^2 := by
  split
  · rw [pow_zero,one_pow]
    exact (mul_le_of_le_one_right (amp_low _ _) (amp_high _ _)).trans (amp_high _ _)
  rw [pow_one]
  exact u _ _ _ p (by assumption)

theorem hits_cons (n x : ℕ) (c : Bool) (w : List Bool) :
    hits n x (c::w) = (if carry n x c = 0 then 0 else 1) +
      hits (n-1) (parent n x c) w := by
  rw [hits,digits,marks_cons]
  rfl

theorem Penalty.square (u : Penalty A) (l : w.length ≤ n) (ne : w ≠ []) (x : ℕ) :
    (A.r*product n x w)^2 ≤ amplitude n x*(A.r^hits n x w)^2 := by
  induction w generalizing n x with
  | nil => contradiction
  | cons c w ih =>
    rw [List.length_cons] at l
    rw [product,hits_cons,pow_add]
    have p := amp_low n x
    by_cases q : w = []
    · subst w
      simp only [product,hits,digits,show marks [] = 0 by rfl,pow_zero,mul_one]
      split
      · rw [pow_zero,one_pow,mul_one,mul_pow]
        exact (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ A.pos.le A.lt.le)).trans
          (by rw [sq]; exact mul_le_of_le_one_right p (amp_high _ _))
      rw [pow_one,mul_pow,mul_comm _ (amplitude _ _ ^2),sq (amplitude _ _)]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right p (amp_high _ _)) (sq_nonneg _)
    rw [mul_left_comm A.r,mul_pow,mul_pow (A.r^_)]
    apply (mul_le_mul_of_nonneg_left (ih (by omega) q (parent n x c)) (sq_nonneg _)).trans
    rw [← mul_assoc, sq (amplitude _ _),mul_assoc (amplitude _ _) (amplitude _ _),
      ← mul_assoc (amplitude _ _) ((A.r^_)^2)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (u.edge (by omega) _ _) p) (sq_nonneg _)

end
end ConjectureLab.Collatz.Route
