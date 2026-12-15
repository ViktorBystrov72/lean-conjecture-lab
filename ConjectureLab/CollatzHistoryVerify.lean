module

public import ConjectureLab.CollatzHistoryCut
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Soundness of the short-gap certificate
-/

@[expose] public section
namespace ConjectureLab.Collatz.Histories

open Finset Filter Partners Frontier Savings Spectrum DyadicMin Increments InverseMass Periods Profiles
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

variable {g e : ℕ}

theorem next_state (a : certify (k+1) p q D = true) (h : g = 1 ∨ g = 2)
    (l : 0 < e) (f : 2^e*(2^g*D+q) + 2*(2^g*p) = 3*m) :
    (2^g*p)*3^k ≤ 2^k*m ∨
    (2^g*p ≤ m ∧ ((2^g*p = 2^e*q ∧ m = 2^g*p) ∨
      certify k (2^g*p) (2^e*q) (m-2^g*p) = true)) := by
  let next := fun P Q E => if P = Q ∧ E = 0 then true else certify k P Q E
  have h₁ : gapsOK 64 next k (2^g*p) (2*q) (2*(2^g*D+q)) = true := by
    rw [certify,Bool.and_eq_true] at a
    rcases h with rfl|rfl
    · exact a.1
    exact a.2
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
  have b := gaps_test h₁ j
  rw [← mul_assoc (2^j) 2,← mul_assoc (2^j) 2,← pow_succ,f] at b
  rcases b with b|b
  · left
    rw [pow_succ] at b
    linarith only [b]
  obtain ⟨r,s⟩ := b (by omega)
  rw [show 3*m/3=m by omega] at s
  refine Or.inr ⟨by omega,?_⟩
  unfold next at s
  split at s
  next u => exact Or.inl ⟨u.1,by omega⟩
  exact Or.inr s

theorem compare_paths (a : Short d t x y) (b : Optimal d s u v) (o : ¬2 ∣ v)
    (r : p*v = q*y+D) (pos : 0 < p) (l : d ≤ k) (h : d ≤ 19)
    (c : certify k p q D = true) : 2^s*(q*x) ≤ (p*2^t)*u := by
  induction a generalizing s u v p q D k with
  | start x _ =>
    obtain ⟨rfl,rfl⟩ := b.unique (base o)
    simp only [pow_zero,one_mul,mul_one]
    omega
  | @last d t x y g z a h₁ e _ ih =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    obtain ⟨s,w,j,f,rfl⟩ := split_optimal b o
    obtain ⟨m,z₁,z₂⟩ := split_difference r e f.step
    have target : 2^s * ((2^j*q)*x) ≤ ((2^g*p)*2^t)*u := by
      rcases next_state c h₁ f.pos z₁ with stop|⟨l₁,next⟩
      · exact discard a.spec.2.2 f.prefixOpt.path (by omega) z₂ stop
      rcases next with ⟨b₁,b₂⟩|next
      · have eq : w = y := Nat.eq_of_mul_eq_mul_left (show 0 < 2^g*p by positivity)
          (by rw [← b₁,b₂] at z₂; omega)
        have m₁ := ih f.prefixOpt f.prefixRead.2
          (show 1*w=1*y+0 by omega) (by decide) (by omega) (by omega) certificate
        rw [← b₁]
        linarith only [Nat.mul_le_mul_left (2^g*p) m₁]
      exact ih f.prefixOpt f.prefixRead.2 (by omega) (by positivity) (by omega) (by omega) next
    rw [pow_add,pow_add]
    linarith only [target]

end
end ConjectureLab.Collatz.Histories
