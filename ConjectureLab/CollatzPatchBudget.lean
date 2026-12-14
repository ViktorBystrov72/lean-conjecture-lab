module

public import ConjectureLab.CollatzPatchClock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# An inverse time bound with a uniform constant

If 2^m a ≤ (2^(m+1) - 1) N and at least 2m odd
positions are available, the extra cost at precision a is at
most a constant times 3^N. At each recursive call N decreases
by one, so the constant is independent of m.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Patches
open Finset

noncomputable section

open Partners Savings
open Positions Frontier

variable {m N a d r : ℕ}

def Enough (m N a : ℕ) := 2^m*a+N ≤ 2^m*(2*N)

theorem Enough.bound (e : Enough m N a) : a ≤ 2*N := by
  unfold Enough at e
  exact Nat.le_of_mul_le_mul_left ((Nat.le_add_right _ _).trans e) (Nat.two_pow_pos m)

theorem Enough.prev (e : Enough (m+1) N a) (eq : r+N+2=a) (p : 0 < N) :
    Enough m (N-1) (2*r+2) := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  unfold Enough at *
  rw [pow_succ,← eq] at e
  simp only [Nat.succ_eq_add_one,Nat.add_sub_cancel] at e ⊢
  linarith only [e]

theorem base_time (le : 2*a ≤ 3*N+7) (hd : 2 ≤ d) :
    Positions.clock a d+2 ≤ worst d+4617*3^N := by
  have q := clock_two (a := a) (h := (a+1)/3) (by omega) hd
  apply q.trans
  apply Nat.add_le_add_left
  rw [← pow_mul]
  have b := Nat.pow_le_pow_right (by decide : 0 < 3)
    (show ((a+1)/3+1)*2 ≤ N+5 by omega)
  rw [pow_add] at b
  linarith only [b]

theorem worst_mono_two (d : ℕ) : worst d ≤ worst (2+d) := by
  have q := worst_le.mpr (trim (worst_covers (2+d)) (by decide : 0 < 2)).cover
  omega

theorem budget (p : 0 < m) (hd : 2*m ≤ d) (e : Enough m N a) :
    Positions.clock a d+2 ≤ worst d+4617*3^N := by
  induction m generalizing N a d with
  | zero => omega
  | succ m ih =>
    by_cases low : 2*a ≤ 3*N+7
    · exact base_time low (by omega)
    have u := e.bound
    have g : 0 < m := by
      by_contra! h
      rw [show m=0 by omega] at e
      change 2*a+N ≤ 2*(2*N) at e
      omega
    obtain ⟨j,rfl⟩ : ∃ j, d=j+2 := ⟨d-2,by omega⟩
    let R := a-N-2
    let l := 2*N+4-a
    have B := ih (d := j) g (by omega)
      (e.prev (r := R) (by unfold R; omega) (by omega))
    have q := recurrence (show l+2 ≤ R by unfold l R; omega) (show 0 < j by omega)
    rw [show 2*R+l=a by unfold R l; omega,show R+l=N+2 by unfold R l; omega] at q
    have t := worst_mono_two j
    rw [add_comm 2 j] at t
    have X : 3^N = 3^(N-1)*3 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    rw [pow_add 3 N] at q
    linarith only [B,q,t,X,Nat.zero_le (3^N)]

/-- The number of required positions grows only logarithmically
with the precision a. -/
theorem half (p : 0 < m) (hd : 2*m ≤ d) (bits : a/2+1 ≤ 2^m) :
    Positions.clock a d+2 ≤ worst d+13851*3^(a/2) := by
  have e : Enough m (a/2+1) a := by
    unfold Enough
    have h := Nat.mul_le_mul_left (2^m) (show a+1 ≤ 2*(a/2+1) by omega)
    rw [mul_add _ a,mul_one] at h
    omega
  have u := budget p hd e
  rw [pow_succ] at u
  omega

end
end Patches
end ConjectureLab.Collatz
