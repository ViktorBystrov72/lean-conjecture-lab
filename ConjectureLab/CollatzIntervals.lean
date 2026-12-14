module

public import ConjectureLab.CollatzIntervalWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Sparse images of arbitrary intervals

The width alone fixes both the bound and the number of steps.
Count each distinct pair of endpoint and odd count once.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Periods
open Finset

namespace Intervals

variable {k H m a B : ℕ} {s : Finset ℕ}

/-- Either budget suffices, and the shorter one can be chosen at each width. -/
def Enough (k H : ℕ) : Prop := k * (k + 3) ≤ 6*H ∨ 11400*k ≤ H

private theorem shrink (time : Enough (k+4) H) :
    k+4 ≤ H ∧ ∀ j ≤ reduced k + 1, Enough j (H-(k+4)) := by
  obtain ⟨le, drop⟩ := drop_reduced k
  rcases time with h | h
  · have b : k+4 ≤ H := by nlinarith
    refine ⟨b, fun j hj => Or.inl ?_⟩
    have bound := Nat.mul_le_mul (show j ≤ k+1 by omega) (show j+3 ≤ k+4 by omega)
    nlinarith [Nat.sub_add_cancel b]
  exact ⟨by omega, fun _ _ => Or.inr (by omega)⟩

def label (H x : ℕ) := (orbit shortcut H x, oddSteps H x)

private theorem inj_after (time : k ≤ H) (inj : Set.InjOn (label H) ↑s)
    (count : ∀ x ∈ s, oddSteps k x = a) :
    Set.InjOn (orbit shortcut k) ↑s ∧
    Set.InjOn (label (H-k)) ↑(s.image (orbit shortcut k)) := by
  let append (z : ℕ × ℕ) := (z.1,a+z.2)
  have comp (x : ℕ) (hx : x ∈ s) : label H x =
      append (label (H-k) (orbit shortcut k x)) := by
    change label H x = (orbit shortcut (H-k) (orbit shortcut k x),
      a+oddSteps (H-k) (orbit shortcut k x))
    rw [← count x hx, ← oddSteps_add, ← shortcut_orbit_add, Nat.add_sub_of_le time]
    rfl
  constructor
  · intro x hx y hy eq
    apply inj hx hy
    rw [comp x hx, comp y hy, eq]
  · intro x hx y hy eq
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hy
    exact congrArg (orbit shortcut k) (inj hb hc (by rw [comp b hb, comp c hc, eq]))

/-- There are at most two consecutive input quotients. At one odd
count, this places the image in two consecutive ternary blocks. -/
theorem image_band {x : ℕ} (lo : B ≤ x) (hi : x < B+2^k) (count : oddSteps k x = a) :
    3^a*(B/2^k) ≤ orbit shortcut k x ∧
    orbit shortcut k x < 3^a*(B/2^k)+2*3^a := by
  have eq := (shortcut_digit_split k x).2.2
  rw [count] at eq
  have l := Nat.div_le_div_right lo (c := 2^k)
  have u := Nat.div_le_div_right hi.le (c := 2^k)
  rw [Nat.add_div_right _ (by positivity)] at u
  rw [eq] at l u
  constructor
  · rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le (by positivity)).mp l
  · have e := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 3^a)).mp
      (show orbit shortcut k x / 3^a < B/2^k+2 by omega)
    rwa [Nat.add_mul, Nat.mul_comm (B/2^k)] at e

private theorem accumulate (k a m : ℕ) (cap : 3^a ≤ 2^m)
    (charge : ∀ b ≤ a, ∀ j ≤ m, 3^b ≤ 2^j → ∀ u ⊆ s,
      (∀ x ∈ u, oddSteps k x = b) → (u.card : ℝ) ≤ 6*rate^(j+1))
    (low : ∀ x ∈ s, oddSteps k x ≤ a) :
    (s.card : ℝ) ≤ 13*rate^(m+1) := by
  have pos := rate_pos
  induction a generalizing m s with
  | zero =>
    have first := charge 0 le_rfl m le_rfl cap s (by exact fun _ hx => hx)
      (fun x hx => Nat.eq_zero_of_le_zero (low x hx))
    linarith only [first, show (0:ℝ) < rate^(m+1) by positivity]
  | succ a ih =>
    cases m with
    | zero =>
      have le : 3^1 ≤ 3^(a+1) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [pow_zero] at cap
      rw [pow_one] at le
      omega
    | succ m =>
      let P (x : ℕ) := oddSteps k x = a+1
      have top := charge (a+1) le_rfl (m+1) le_rfl cap (s.filter P)
        (filter_subset _ _) (fun _ hx => (mem_filter.mp hx).2)
      have smaller : 3^a ≤ 2^m := by rw [pow_succ, pow_succ] at cap; omega
      have rest : ((s.filter (fun x => ¬P x)).card : ℝ) ≤ 13 * rate^(m+1) := by
        apply ih m smaller
        · exact fun b hb j hj w u hu => charge b (by omega) j (by omega) w u
            (hu.trans (filter_subset _ _))
        · intro x hx
          obtain ⟨mem, ne⟩ := mem_filter.mp hx
          exact Nat.le_of_lt_succ (lt_of_le_of_ne (low x mem) ne)
      have comp : (13:ℝ) ≤ 7*rate := by norm_num [rate]
      have le := mul_le_mul_of_nonneg_left comp (show (0:ℝ) ≤ rate^(m+1) by positivity)
      rw [← card_filter_add_card_filter_not (s := s) P, Nat.cast_add]
      rw [pow_succ rate (m+1)] at top ⊢
      linarith only [top, rest, le]

private theorem small (hk : k < 4) (inside : ∀ x ∈ s, B ≤ x ∧ x < B+2^k) :
    (s.card : ℝ) ≤ 6*rate^k := by
  have size : s.card ≤ 2^k := by
    rw [← card_range (2^k)]
    apply card_le_card_of_injOn (fun x => x-B)
    · intro x hx
      apply mem_range.mpr
      change x-B < 2^k
      have := inside x hx
      omega
    · intro x hx y hy eq
      have := inside x hx
      have := inside y hy
      change x-B = y-B at eq
      omega
  have real : (s.card : ℝ) ≤ 2^k := by exact_mod_cast size
  apply real.trans
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;>
    norm_num [rate]

theorem bound (inside : ∀ x ∈ s, B ≤ x ∧ x < B+2^k)
    (time : Enough k H) (inj : Set.InjOn (label H) ↑s) :
    (s.card : ℝ) ≤ 6*rate^k := by
  induction k using Nat.strong_induction_on generalizing H B s with
  | ind k ih =>
    by_cases short : k < 4
    · exact small short inside
    obtain ⟨b, rfl⟩ : ∃ b, k = b+4 := ⟨k-4, by omega⟩
    obtain ⟨long, budget⟩ := shrink time
    have drop := (drop_reduced b).1
    let P (x : ℕ) := oddSteps (b+4) x ≤ cutoff b
    have light : ((s.filter P).card : ℝ) ≤ 13*rate^(reduced b+1) := by
      apply accumulate (b+4) (cutoff b) (reduced b) (size_reduced b) _
        (fun _ hx => (mem_filter.mp hx).2)
      intro a _ j hj lim u sub count
      have inc : u ⊆ s := sub.trans (filter_subset _ _)
      obtain ⟨early, late⟩ := inj_after long (inj.mono inc) count
      rw [← card_image_of_injOn early]
      apply ih (j+1) (by omega) (B := 3^a*(B/2^(b+4))) _ (budget _ (by omega)) late
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      obtain ⟨lo, hi⟩ := inside x (inc hx)
      obtain ⟨low, up⟩ := image_band lo hi (count x hx)
      rw [pow_succ' 2 j]
      exact ⟨low, up.trans_le (Nat.add_le_add_left (Nat.mul_le_mul_left _ lim) _)⟩
    have hard := heavy (s := s.filter (fun x => ¬ P x))
      (fun x hx => inside x (mem_filter.mp hx).1)
      (fun _ hx => lt_of_not_ge (mem_filter.mp hx).2)
    have upper := light.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ rate_ge (Nat.add_le_add_right drop 1)) (by norm_num))
    have c : 13*rate+(1+tilt)^4 ≤ 6*rate^4 := by norm_num [rate, tilt]
    have pos := rate_pos
    have lim := mul_le_mul_of_nonneg_right c (show (0:ℝ) ≤ rate^b by positivity)
    rw [← card_filter_add_card_filter_not (s := s) P, Nat.cast_add, pow_add]
    rw [pow_succ] at upper
    linarith only [lim, upper, hard]


theorem labelled (inside : ∀ x ∈ s, B ≤ x ∧ x < B+2^k)
    (time : Enough k H) : ((s.image (label H)).card : ℝ) ≤ 6*rate^k := by
  have onto : Set.SurjOn (label H) ↑s ↑(s.image (label H)) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact ⟨y, hy, rfl⟩
  obtain ⟨u, sub, inj, eq⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ onto
  rw [← eq, card_image_of_injOn inj]
  exact bound (fun x hx => inside x (sub hx)) time inj

theorem power {D : ℕ} (pos : 0 < D) (inside : ∀ x ∈ s, B ≤ x ∧ x < B+D)
    (time : Enough (D.log2+1) H) : (s.image (label H)).card^20 ≤ 12^20 * D^19 := by
  have fits (x : ℕ) (hx : x ∈ s) : B ≤ x ∧ x < B+2^(D.log2+1) := by
    have := inside x hx
    have := Nat.lt_log2_self (n := D)
    omega
  have lt := labelled fits time
  have rp := rate_pos
  have cap : ((s.image (label H)).card : ℝ) ≤ 12 * rate^D.log2 := by
    rw [pow_succ] at lt
    have u : rate ≤ 2 := by norm_num [rate]
    linarith only [lt, mul_le_mul_of_nonneg_left u (show (0:ℝ) ≤ rate^D.log2 by positivity)]
  have low : (2:ℝ)^D.log2 ≤ D := by
    exact_mod_cast (Nat.le_log2 pos.ne').mp le_rfl
  have pw : (rate^D.log2)^20 ≤ (D:ℝ)^19 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    apply (pow_le_pow_left₀ (by positivity) rate_power D.log2).trans
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by positivity) low 19
  have claim := pow_le_pow_left₀ (by positivity) cap 20
  rw [mul_pow] at claim
  exact_mod_cast claim.trans (mul_le_mul_of_nonneg_left pw (by positivity))

theorem track_power {D : ℕ} {S : Set ℕ} (h : Track S) (sub : ↑s ⊆ S)
    (pos : 0 < D) (inside : ∀ x ∈ s, B ≤ x ∧ x < B+D) :
    s.card^20 ≤ 12^20 * D^19 := by
  obtain ⟨H, time⟩ : ∃ H, Enough (D.log2+1) H :=
    ⟨11400*(D.log2+1), Or.inr le_rfl⟩
  have inj : Set.InjOn (label H) ↑s := by
    intro x hx y hy eq
    exact (h.iterate H).2 (sub hx) (sub hy) (Prod.mk.inj eq).1
  have estimate := power pos inside time
  rwa [card_image_of_injOn inj] at estimate

end Intervals
end Periods
end ConjectureLab.Collatz
