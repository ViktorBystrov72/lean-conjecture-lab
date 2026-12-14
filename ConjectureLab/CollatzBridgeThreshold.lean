module

public import ConjectureLab.CollatzResidueBridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Sharpness with one additional odd input

Below the period, the missing position of that input can always
be used to specify an unattainable unit target.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Savings
open Finset

noncomputable section

open Partners Frontier

variable {s a v r c k y : ℕ}

theorem single_bit (p : Path s 1 y v) :
    ∃ k < s, 3*y + 2^k = 2^s*v := by
  have py : 0 < y := by
    by_contra! l
    have h := p.2
    rw [show y=0 by omega,show 0 = 2^s*0 by simp,(halves s 0).2] at h
    contradiction
  obtain ⟨k,x,h,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd py.ne' 2 (by decide)
  have lt : k < s := by
    by_contra! l
    obtain ⟨f,rfl⟩ := Nat.exists_eq_add_of_le l
    have e := p.2
    rw [pow_add,mul_assoc,(halves s _).2] at e
    contradiction
  have b := image_of_path p
  rw [grow_scale] at b
  change 2^k*grow x = _ at b
  rw [grow_odd (show x%2 = 1 by omega)] at b
  exact ⟨_,lt,by rw [← b]; ring⟩

theorem necessary_bit (p : Path (r+s) (oddSteps r c+1) y v) (low : y%2^r = c) :
    ∃ k < s, 3*orbit shortcut r c + 2^k ≡ 2^s*v [MOD 3^(oddSteps r c+1)] := by
  obtain ⟨h,f,_⟩ := shortcut_digit_split r y
  rw [low] at h
  rw [low,← h] at f
  have q : Path s 1 (orbit shortcut r y) v := by
    have e := p.2
    rw [oddSteps_add,← h] at e
    exact ⟨(shortcut_orbit_add _ _ _).symm.trans p.1,Nat.add_left_cancel e⟩
  obtain ⟨k,l,eq⟩ := single_bit q
  refine ⟨k,l,?_⟩
  rw [← eq,pow_succ' 3]
  have m : orbit shortcut r c ≡ orbit shortcut r y [MOD 3^oddSteps r c] := by
    rw [f]
    exact Nat.mod_modEq _ _
  exact (m.mul_left' 3).add_right _

/-- The least extra time that works for all units is exactly the
multiplicative order of two modulo the next power of three. -/
theorem bridge_iff (hc : c < 2^r) (s : ℕ) :
    (∀ v, ¬3 ∣ v → ∃ y, Path (r+s) (oddSteps r c+1) y v ∧ y%2^r = c) ↔
    period (oddSteps r c) ≤ s := by
  refine ⟨fun cover => ?_,fun l v u => ?_⟩
  · let a := oddSteps r c
    let b := orbit shortcut r c
    obtain ⟨v,_,e⟩ := Routing.mod_solve (a+1) (2^s) 0
      (Routing.pow32 _ _) (3*b+2^s)
    rw [zero_add] at e
    have u : ¬3 ∣ v := by
      intro dv
      have g := Nat.ModEq.of_dvd (dvd_pow_self 3 (Nat.succ_ne_zero a)) e
      have r₀ := Nat.modEq_zero_iff_dvd.mp (g.symm.trans
        (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right dv (2^s))))
      have h : 3 ∣ 2^s := by omega
      have := Nat.prime_three.dvd_of_dvd_pow h
      omega
    obtain ⟨y,p,low⟩ := cover v u
    obtain ⟨k,l,f⟩ := necessary_bit p low
    have z : 2^k ≡ 2^s [MOD 3^(a+1)] :=
      Nat.ModEq.add_left_cancel (Nat.ModEq.refl (3*b)) (f.trans e)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l.le
    rw [pow_add 2] at z
    have q : 2^j ≡ 1 [MOD 3^(a+1)] :=
      Nat.ModEq.cancel_left_of_coprime (Routing.pow32 _ _) (by rw [mul_one]; exact z.symm)
    exact (period_min (by omega) q).trans (Nat.le_add_left _ _)
  · obtain ⟨y,p,e,_⟩ := bridge u hc l
    exact ⟨y,p,e⟩

end
end Savings
end ConjectureLab.Collatz
