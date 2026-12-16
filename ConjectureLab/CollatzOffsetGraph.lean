module

public import ConjectureLab.CollatzDelayPositions
public import ConjectureLab.CollatzPositionCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A finite offset graph without a table of dense words

The states at a fixed binary position and odd count are indexed by
one integer less than or equal to (3/2)^a - 1. Even long stretches
between successive positions need no Collatz states as input.
-/

@[expose] public section
namespace ConjectureLab.Collatz.OffsetGraph

open Positions Delays

variable {x d W s a w v k t j : ℕ}

/-- The offset bound is sharp when the last a positions are all occupied. -/
theorem envelope (p : Pattern s a w) :
    2^a * (w + 2^s) ≤ 3^a * 2^s := by
  induction p with
  | nil => simp
  | @snoc k s a w p l ih =>
    have h : 2 * 2^k ≤ 2^s := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by decide) l
    have ha := Nat.pow_le_pow_left (show 2 ≤ 3 by decide) a
    rw [pow_succ,pow_succ]
    have t := Nat.mul_le_mul_left (2^a) h
    have g := Nat.mul_le_mul_left (3^a) h
    have u : 3^a*(2*2^k) + 2^a*2^s ≤ 3^a*2^s + 2^a*(2*2^k) := by
      have z := Nat.mul_le_mul_right (2^s-2*2^k) ha
      rw [Nat.mul_sub,Nat.mul_sub] at z
      omega
    linarith only [ih,u,t,g]

/-- The completed offset W prescribes the low s bits of the prefix offset. -/
structure Cell (d W s a w : ℕ) : Prop where
  count : a ≤ d
  low : 3^(d-a)*w ≡ W [MOD 2^s]
  bound : 2^a*(w+2^s) ≤ 3^a*2^s

theorem Cell.index (p : Cell d W s a w) : w/2^s < 3^a/2^a := by
  have h : 2^a*((w/2^s+1)*2^s) ≤ 3^a*2^s := by
    apply le_trans _ p.bound
    rw [Nat.succ_mul]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.div_mul_le_self _ _) _)
  rw [← Nat.mul_assoc] at h
  exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos a)).mpr
    (by rw [Nat.mul_comm]; exact Nat.le_of_mul_le_mul_right h (Nat.two_pow_pos s))

theorem Cell.unique (p : Cell d W s a w) (q : Cell d W s a v)
    (same : w/2^s = v/2^s) : w = v := by
  have h : w ≡ v [MOD 2^s] := Nat.ModEq.cancel_left_of_coprime
    (Routing.pow32 (d-a) s).symm (p.low.trans q.low.symm)
  have u := Nat.div_add_mod w (2^s)
  rw [same,show w%2^s=v%2^s from h,Nat.div_add_mod] at u
  exact u.symm

/-- Both edges are arithmetic. No intermediate orbit values are supplied. -/
inductive Seen (d W : ℕ) : ℕ → ℕ → ℕ → Prop
  | start : Seen d W 0 0 0
  | skip {s a w : ℕ} (prev : Seen d W s a w) (ok : Cell d W (s+1) a w) :
      Seen d W (s+1) a w
  | take {s a w : ℕ} (prev : Seen d W s a w) (ok : Cell d W (s+1) (a+1) (3*w+2^s)) :
      Seen d W (s+1) (a+1) (3*w+2^s)

theorem Seen.cell (r : Seen d W s a w) : Cell d W s a w := by
  cases r with
  | start => constructor <;> simp [Nat.ModEq,Nat.mod_one]
  | skip _ h | take _ h => exact h

theorem Seen.sound (r : Seen d W s a w) : Pattern s a w := by
  induction r with
  | start => exact .nil _
  | skip _ _ ih => exact ih.later (Nat.le_succ _)
  | take _ _ ih => exact ih.snoc (Nat.lt_succ_self _)

theorem Seen.extend (r : Seen d W k a w) (l : k ≤ s)
    (e : 3^(d-a)*w ≡ W [MOD 2^s]) : Seen d W s a w := by
  induction s with
  | zero => simpa only [Nat.eq_zero_of_le_zero l] using r
  | succ s ih =>
    rcases Nat.eq_or_lt_of_le l with h|h
    · rwa [← h]
    have u := ih (by omega) (Nat.ModEq.of_dvd (Nat.pow_dvd_pow 2 (Nat.le_succ s)) e)
    exact u.skip ⟨r.cell.count,e,envelope (r.sound.later l)⟩

theorem complete (p : Pattern s a w) (c : a ≤ d) (e : 3^(d-a)*w ≡ W [MOD 2^s]) :
    Seen d W s a w := by
  induction p with
  | nil =>
    exact Seen.start.extend (Nat.zero_le _) e
  | @snoc k s a w p l ih =>
    have q : 3^(d-a)*(w) ≡ W [MOD 2^k] := by
      have r := Nat.ModEq.of_dvd (Nat.pow_dvd_pow 2 l.le) e
      rw [mul_add,← mul_assoc,← pow_succ,show d-(a+1)+1=d-a by omega] at r
      exact (show 3^(d-a)*w ≡ 3^(d-a)*w+3^(d-(a+1))*2^k [MOD 2^k] from
        (Nat.add_mul_mod_self_right _ _ _).symm).trans r
    have u := ih (by omega) q
    have a' : Cell d W (k+1) (a+1) (3*w+2^k) :=
      ⟨c,Nat.ModEq.of_dvd (Nat.pow_dvd_pow 2 l) e,envelope (p.snoc (Nat.lt_succ_self _))⟩
    exact (u.take a').extend l e

theorem seen_iff : Seen d W s d W ↔ Pattern s d W := by
  refine ⟨Seen.sound,fun p => complete p le_rfl ?_⟩
  simp [Nat.ModEq]

/-- The last two slots are reserved for the divisions from 4. -/
theorem clock_iff (p : 0 < x) :
    Clock x t d ↔ ∃ W, 3^d*x+W=2^t ∧ Seen d W (t-2) d W := by
  simp only [seen_iff,clock_iff_sum p]
  exact exists_congr fun _ => and_comm

end ConjectureLab.Collatz.OffsetGraph
