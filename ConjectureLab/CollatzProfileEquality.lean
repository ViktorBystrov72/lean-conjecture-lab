module

public import ConjectureLab.CollatzProfilePair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# When the entire sum of origin weights is used
-/

@[expose] public section
namespace ConjectureLab.Collatz.Profiles

open Finset Filter Partners Frontier Savings Spectrum DyadicMin Increments InverseMass Periods
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

theorem price_pos (p : 0 < n) (a : InjectiveOrbit n) (c : ℤ) : 0 < price n c :=
  (survival_positive_iff (source_spec p c).pos).mpr ((source_spec p c).align.injective a)

theorem full_link (r : Pair d t s x y z) (l : 0 < d)
    (e : Increments.increment d x = 1) : Linked x y := by
  have h : 2^t*y = 2^s*(3*x+1) := by
    have f := r.signed
    rw [e] at f
    exact_mod_cast (show (2:ℝ)^t*y = 2^s*(3*x+1) by linarith only [f])
  rcases r.cases l with g|g|g|g
  · linarith only [g.2.2,e]
  · linarith only [g.2.2,e]
  · rcases g.1 with rfl|rfl
    · rw [pow_add,mul_assoc] at h
      exact Or.inl (Nat.eq_of_mul_eq_mul_left (by positivity) h).symm
    rw [pow_add,mul_assoc] at h
    exact Or.inr (Nat.eq_of_mul_eq_mul_left (by positivity) h).symm
  linarith only [g.2.2,e]

theorem link_iff (p : 0 < n) (a : InjectiveOrbit n) (c : ℤ) :
    change n c = price n (c+1)/3 ↔ Linked (source n (c+1)) (source n c) := by
  constructor
  · intro h
    obtain ⟨_,_,_,_,l,r⟩ := at_odd p c
    refine full_link r l (mul_left_cancel₀ (price_pos p a (c+1)).ne' ?_)
    change survival (source n (c+1)) * _ = survival (source n (c+1)) * 1
    rw [← pair_change r,mul_one]
    change 3 * change n c = price n (c+1)
    rw [h]
    ring
  intro r
  have h : 3 * change n c = price n (c+1) := linked_price (source_spec p _).odd r
  linarith only [h]

theorem mass_equality (u : ¬3 ∣ n) (a : InjectiveOrbit n) :
    3 * summit n = (∑' c, price n c) ↔
      ∀ c, Linked (source n (c+1)) (source n c) := by
  have p : 0 < n := by omega
  constructor
  · intro h c
    apply (link_iff p a c).mp
    by_contra e
    have f := (next_price u a).div_const 3
    have g := (variation u a).of_abs.tsum_lt_tsum
      (fun j => (change_bounds p j).2) (lt_of_le_of_ne (change_bounds p c).2 e) f
    rw [profile_sum u a,tsum_div_const,shifted_price] at g
    linarith only [h,g]
  intro h
  have f : (∑' c, change n c) = ∑' c : ℤ, price n (c+1)/3 :=
    tsum_congr (fun c => (link_iff p a c).mpr (h c))
  rw [profile_sum u a,tsum_div_const,shifted_price] at f
  linarith only [f]

end
end ConjectureLab.Collatz.Profiles
