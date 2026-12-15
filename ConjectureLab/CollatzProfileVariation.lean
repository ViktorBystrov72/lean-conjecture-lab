module

public import ConjectureLab.CollatzProfileChanges
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Absolute variation of the integer profile and the inverse mass bound
-/

@[expose] public section
namespace ConjectureLab.Collatz.Profiles

open Finset Filter Partners Frontier Savings Spectrum DyadicMin Increments InverseMass Periods
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

theorem shifted_price (n : ℕ) : (∑' c : ℤ, price n (c+1)) = ∑' c, price n c :=
  (Equiv.addRight (1:ℤ)).tsum_eq (price n)

theorem next_price (u : ¬3 ∣ n) (a : InjectiveOrbit n) :
    Summable fun c : ℤ => price n (c+1) :=
  (price_summable u a).comp_injective (Equiv.addRight (1:ℤ)).injective

theorem variation (u : ¬3 ∣ n) (a : InjectiveOrbit n) :
    Summable (fun c => |change n c|) :=
  Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (change_abs (by omega))
    (((next_price u a).div_const 3).add ((price_summable u a).mul_left (3/16)))

theorem variation_bound (u : ¬3 ∣ n) (a : InjectiveOrbit n) :
    (∑' c, |change n c|) ≤ 25/48 * InverseMass.limit n := by
  have f := (next_price u a).div_const 3
  have g := (price_summable u a).mul_left (3/16)
  have h := (variation u a).tsum_le_tsum (change_abs (by omega)) (f.add g)
  rw [f.tsum_add g,tsum_div_const,shifted_price,tsum_mul_left] at h
  linarith only [h,price_bound u a]

theorem profile_sum (u : ¬3 ∣ n) (a : InjectiveOrbit n) :
    ∑' c, change n c = summit n := by
  have p : 0 < n := by omega
  have r : Summable fun j : ℕ => change n j :=
    (variation u a).of_abs.comp_injective Nat.cast_injective
  have l : Summable fun j : ℕ => change n (-(j+1:ℤ)) :=
    (variation u a).of_abs.comp_injective (show Function.Injective
      (fun j : ℕ => -(j+1:ℤ)) from fun _ _ e => by dsimp only at e; omega)
  have f := r.hasSum.tendsto_sum_nat.add l.hasSum.tendsto_sum_nat
  rw [tsum_of_nat_of_neg_add_one r l]
  refine tendsto_nhds_unique f ?_
  have h := tendsto_natCast_atTop_atTop (R:=ℤ)
  have t := ((right_limit p).comp h).sub ((left_limit p a).comp (tendsto_neg_atTop_atBot.comp h))
  rw [sub_zero] at t
  refine t.congr' (Eventually.of_forall ?_)
  intro j
  dsimp only [Function.comp_def]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ,sum_range_succ,change,change,Nat.cast_succ,
      show -((j:ℤ)+1)+1 = -(j:ℤ) by omega]
    linarith only [ih]

theorem summit_bound (u : ¬3 ∣ n) (a : InjectiveOrbit n) :
    3 * summit n ≤ (∑' c, price n c) := by
  have f := (next_price u a).div_const 3
  have h := (variation u a).of_abs.tsum_le_tsum (fun c => (change_bounds (by omega) c).2) f
  rw [profile_sum u a,tsum_div_const,shifted_price] at h
  linarith only [h]

end
end ConjectureLab.Collatz.Profiles
