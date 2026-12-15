module

public import ConjectureLab.CollatzDualCopies
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Thirteen ordinary steps are optimal even for identical infinite readings
-/

@[expose] public section
namespace ConjectureLab.Collatz.BinaryReadings

open Filter Finset LeadTrit Partners Real Periods
open Palindrome (rank residue ones ones_step ones_add ones_sum)

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c : ℕ}

open Census Delays

theorem pair :
    ∃ f, Copies 1 1 0 11 2 f ∧ ∀ x, 0 < x →
      reading (f x) = reading (f x+1) ∧ ∀ d, reading (f x) (d+5) = reading x (d+3)+11 := by
  obtain ⟨f,c,h⟩ := thirteen
  refine ⟨f,c,fun x p => ?_⟩
  obtain ⟨m,u,_,w⟩ := h x p
  have g : 0 < f x := p.trans_le (c.lower p)
  have v : Fusion.Run 3 4 1 := by
    intro i l
    rcases (by omega : i=0 ∨ i=1) with rfl|rfl <;> exact ⟨rfl,rfl⟩
  have a : f x ≡ 4 [MOD 2^3] := m
  refine ⟨agree (v.congr a 1 le_rfl) (by norm_num; omega),fun d => ?_⟩
  have b : orbit grow (d+3) (f x) = 2^11 * orbit grow (d+1) x := by
    have z := w 0 (by decide)
    rw [Nat.add_zero] at z
    rw [add_comm d 3,add_comm d 1,grow_add 3,grow_add 1,z,grow_scale]
  rw [show d+5=d+3+2 by omega,shifted g,show d+3=d+1+2 by omega,shifted p,
    position,position,b]
  have l : Nat.log 2 (2^11 * orbit grow (d+1) x) =
      Nat.log 2 (orbit grow (d+1) x)+11 := by
    have e := grows p (d+1)
    have y := Nat.log_div_base_pow 2 (2^11*orbit grow (d+1) x) 11
    rw [Nat.mul_div_cancel_left _ (by positivity)] at y
    have q := (Nat.le_log_iff_pow_le (by decide : 1 < 2)
      (by positivity : 2^11 * orbit grow (d+1) x ≠ 0)).mpr (Nat.le_mul_of_pos_right _ e)
    omega
  omega

def Paired (c : ℕ) : Prop :=
  ∀ x : ℕ, 0 < x → ∃ z, 0 < z ∧ reading z = reading (z+1) ∧
    ∀ i ≤ 1, ∀ D, Arrival (z+i) D ↔ ∃ N, Arrival x N ∧ D=N+c

theorem paired_iff : Paired c ↔ 13 ≤ c := by
  constructor
  · intro g
    apply pair_shift_least
    intro x p
    obtain ⟨z,b,_,f⟩ := g x p
    exact ⟨z,b,f⟩
  intro h x p
  obtain ⟨f,g,w⟩ := pair
  let b := c-13
  have q : 0 < 2^b*x := by positivity
  refine ⟨_,q.trans_le (g.lower q),(w _ q).1,fun i l D => ?_⟩
  have a := (power_translation b x).trans (g.copy q i l)
  rw [a.arrivals p (by have := g.lower q; omega),show b+11+(0+2)=c by unfold b; omega]

end
end ConjectureLab.Collatz.BinaryReadings
