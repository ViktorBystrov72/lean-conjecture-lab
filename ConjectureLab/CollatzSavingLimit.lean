module

public import ConjectureLab.CollatzSavingBlocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# An upper bound on savings for any start missing one

The only finite trajectory input is a check up to 256 in the kernel.
Above that threshold the growth added by the low bit is small enough
to separate the savings from those supplied after a visit to one.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Savings
open Finset

noncomputable section

open Partners Frontier

variable {n m k d s : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem initial :
    ∀ i < 257, 0 < i → orbit shortcut 82 i = 1 ∨ orbit shortcut 82 i = 2 := by
  decide +kernel

theorem small_reaches (pn : 0 < n) (le : n ≤ 256) : ReachesOne step n := by
  apply (reachesOne_iff_shortcut _).mpr
  rcases initial n (by omega) pn with e | e
  · exact ⟨_,e⟩
  · exact ⟨82+1,by rw [shortcut_orbit_add,e]; rfl⟩

theorem scale_miss (h : ¬ReachesOne step (2^k*n)) :
    ¬ReachesOne step n := by
  exact fun a => h (reachesOne_of_shortcut_meeting
    (show orbit shortcut k (2^k*n) = orbit shortcut 0 n from (halves k n).1) a)

private theorem step_bound (pn : 0 < n) (h : ¬ReachesOne step n) :
    256*grow n ≤ 769*n := by
  obtain ⟨k,x,odd,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd pn.ne' 2 (by decide)
  have px : 0 < x := by omega
  have big : 256 < x := by
    by_contra! le
    exact scale_miss h (small_reaches px le)
  have e : grow (2^k*x) = 2^k*(3*x+1) := by
    have a := grow_scale 1 k x
    change grow _ = 2^k*grow x at a
    rwa [grow_odd (by omega : x%2=1)] at a
  rw [e,mul_left_comm 256,mul_left_comm 769]
  exact Nat.mul_le_mul_left _ (by omega)

theorem missed_growth (pn : 0 < n) (h : ¬ReachesOne step n) (d : ℕ) :
    256^d * orbit grow d n ≤ 769^d*n := by
  induction d generalizing n with
  | zero => simp [orbit]
  | succ d ih =>
    have p : 0 < grow n := positive pn 1
    have q : ¬ReachesOne step (grow n) := by
      intro a
      obtain ⟨j,t,e⟩ := (reaches_iff_grow p).mp a
      exact h ((reaches_iff_grow pn).mpr ⟨j+1,t,e⟩)
    rw [orbit,pow_succ',mul_assoc,pow_succ 769,mul_assoc]
    exact (Nat.mul_le_mul_left 256 (ih p q)).trans (by
      rw [mul_left_comm]; exact Nat.mul_le_mul_left _ (step_bound pn h))

theorem bound (pn : 0 < n) (h : ¬ReachesOne step n)
    (e : orbit grow d n = 2^k * orbit grow d m) :
    768^d*(2^k*m) ≤ 769^d*n := by
  have b := missed_growth pn h d
  rw [e] at b
  rw [show (768:ℕ)=256*3 by decide,mul_pow,mul_assoc,mul_left_comm (3^d)]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (grow_lower m d))).trans b

set_option exponentiation.threshold 3000 in
private theorem margin (hs : 0 < s) :
    (769^(420*s))^5 * 2^s < (768^(420*s))^5 * (2^s)^5 := by
  have a : 769^2100*2 < 768^2100*2^5 := by decide +kernel
  have b := Nat.pow_lt_pow_left a hs.ne'
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul] at b
  rw [← pow_mul,← pow_mul,← pow_mul,show 420*s*5=2100*s by omega,mul_comm s 5]
  exact b

/-- Unless the orbit reaches one, every such replacement contracts
the fifth power of the start by a factor strictly larger than 2^s. -/
theorem contracts (pn : 0 < n) (h : ¬ReachesOne step n) (hs : 0 < s)
    (e : orbit grow (420*s) n = 2^s * orbit grow (420*s) m) :
    2^s*m^5 < n^5 := by
  have b := Nat.pow_le_pow_left (bound pn h e) 5
  rw [mul_pow,mul_pow (2^s),mul_pow] at b
  have low := Nat.mul_le_mul_right (2^s) b
  have hi := Nat.mul_lt_mul_of_pos_right (margin hs) (Nat.pow_pos pn : 0 < n^5)
  apply Nat.lt_of_mul_lt_mul_left (a := (768^(420*s))^5*(2^s)^5)
  linarith only [low,hi]

end
end Savings
end ConjectureLab.Collatz
