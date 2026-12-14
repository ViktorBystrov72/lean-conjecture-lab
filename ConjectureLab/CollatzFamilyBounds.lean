module

public import ConjectureLab.CollatzResidueFamilies
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Families in an exponentially small relative interval

At a start reaching one the affine upper bound is a power of
two divided by 3^d. A saving of k bits still leaves room for
an exponentially small relative error, uniformly in all the
allowed low blocks and in the meeting depth.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Positions
open Finset

noncomputable section

open Partners Frontier Savings

variable {n a i d s r b q k t j L X K : ℕ}

theorem after_power (h : orbit grow a n = 2^i) (l : a ≤ d) :
    orbit grow d n = 2^(i+2*(d-a)) := by
  rw [← Nat.add_sub_of_le l,grow_add,h,grow_powers]
  congr 3
  omega

private theorem relative (h : orbit grow a n = 2^i)
    (budget : 210*(K+2*a+1+k+L) ≤ d)
    (e : orbit grow d n ≤ 3^d*(2^k*X)+K*2^(k+Routing.clock d)) :
    2^L*(orbit grow d n-3^d*(2^k*X)) < orbit grow d n := by
  have le : 2^L*(K*2^(k+Routing.clock d)) < orbit grow d n := by
    rw [after_power h (by omega)]
    apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left
      (Nat.mul_lt_mul_of_pos_right (show K < 2^K from Nat.lt_two_pow_self)
        (Nat.two_pow_pos (k+Routing.clock d))) (Nat.two_pow_pos L))
    rw [← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold Routing.clock; omega)
  exact (Nat.mul_le_mul_left _ (Nat.sub_le_iff_le_add'.mpr e)).trans_lt le

/-- The relative error is strictly less than 2^(-L) at the left
end of the interval, hence also at each individual witness. -/
theorem families_after_one (pn : 0 < n) (reach : ReachesOne step n) :
    ∃ A : ℕ, ∀ {d k L r q b j t : ℕ}, A+210*(k+L) ≤ d → 0 < j → Cover q j t →
      r+t+4*q+6*b ≤ k → ∃ X, 0 < X ∧ Family n d k X r q b ∧
        3^d*(2^k*X) ≤ orbit grow d n ∧
        2^L*(orbit grow d n-3^d*(2^k*X)) < orbit grow d n := by
  obtain ⟨a,i,h⟩ := (reaches_iff_grow pn).mp reach
  obtain ⟨A,_,save⟩ := after_one pn reach
  obtain ⟨K,good⟩ := family_near
  refine ⟨A+210*(K+2*a+1),?_⟩
  intro d k L r q b j t high hj p room
  have jt : j ≤ t := (worst_bounds _).1.trans (p.lower hj)
  obtain ⟨X,f,lo,e⟩ := good pn (save d k (by omega)) hj p room (by omega)
  have l := relative h (by omega : 210*(K+2*a+1+k+L) ≤ d) e
  refine ⟨X,?_,f,lo,l⟩
  by_contra! z
  rw [show X=0 by omega,mul_zero,mul_zero,Nat.sub_zero] at l
  exact l.not_ge (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos L))

/-- The 420s-th image supplies all these tables, with at least s
bits of relative precision up to a constant additive delay in s. -/
theorem diagonal (pn : 0 < n) (reach : ReachesOne step n) :
    ∃ S : ℕ, ∀ s ≥ S, ∀ {r q b j t : ℕ}, 0 < j → Cover q j t →
      r+t+4*q+6*b ≤ s → ∃ X, 0 < X ∧ Family n (420*s) s X r q b ∧
        2^(s-S)*(orbit grow (420*s) n-3^(420*s)*(2^s*X)) < orbit grow (420*s) n := by
  obtain ⟨A,g⟩ := families_after_one pn reach
  refine ⟨A,fun s hs r q b j t hj p room => ?_⟩
  obtain ⟨X,x,f,_,e⟩ := g (by omega : A+210*(s+(s-A)) ≤ 420*s) hj p room
  exact ⟨X,x,f,e⟩

end
end Positions
end ConjectureLab.Collatz
