module

public import ConjectureLab.CollatzCarrierTest
public import ConjectureLab.CollatzMarkedParity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Testing all visits to the sparse set from one parity word

A gap is indexed by its length minus one. The uncertain windows are
disjoint, and twenty extra parity symbols determine each uncertain input.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Carrier

open Real Bernstein
noncomputable section

variable {x y i j k a b : ℕ} {rate : Rate}

structure Crossing (x j : ℕ) : Prop where
  pos : 0 < x
  above : 0 < tilt x (j+1)
  before : ∀ i ≤ j, tilt x i ≤ 0

theorem Crossing.member_iff (g : Crossing x j) (rate : Rate := original) :
    Member x rate ↔ x%2 = 1 ∧ x^rate.num ≤ cutoff^rate.num * 2^(rate.den*j) := by
  refine ⟨fun h => ⟨h.odd,h.short g.above⟩,?_⟩
  rintro ⟨e,l⟩
  refine ⟨g.pos,?_⟩
  rintro (z|⟨i,h,t⟩)
  · omega
  have ji : j ≤ i := by
    by_contra! f
    exact (g.before _ f).not_gt h
  exact ((fits_iff g.pos i rate).mp t).not_ge (l.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ ji))))

/-- Distance above the test threshold, in natural logarithms. -/
def margin (x j : ℕ) (rate : Rate := original) : ℝ :=
  rate.num * log x - rate.num * log cutoff - rate.den * (j:ℝ) * log 2

theorem Crossing.interior (g : Crossing x j) (p : 0 < i) (l : i ≤ j)
    (w : Crossing (orbit shortcut i x) k) (rate : Rate := original) :
    margin x j rate + 2 * log 2 < margin (orbit shortcut i x) k rate := by
  have b : i+k ≤ j := by
    by_contra! q
    obtain ⟨r,hr⟩ : ∃ r ≤ k, j+1 = i+r := ⟨j+1-i,by omega,by omega⟩
    have a := g.above
    rw [hr.2,tilt_add] at a
    linarith only [a,g.before i l,w.before _ hr.1]
  have t : (i:ℝ)+k ≤ j := by exact_mod_cast b
  have u : (1:ℝ) ≤ i := by exact_mod_cast p
  have z : log x ≤ log (orbit shortcut i x) + i * log 2 / 100000 := by
    linarith only [lower g.pos i,g.before i l]
  unfold margin
  linarith only [rate.stride i,log_two_pos,
    mul_le_mul_of_nonneg_right u log_two_pos.le,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right t log_two_pos.le)
      (Nat.cast_nonneg (α := ℝ) rate.den),
    mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α := ℝ) rate.num)]

structure Border (x j : ℕ) (rate : Rate := original) : Prop extends Crossing x j where
  low : -log 2 ≤ margin x j rate
  high : margin x j rate ≤ log 2

theorem Border.disjoint (g : Border x j rate) (p : 0 < i)
    (w : Border (orbit shortcut i x) k rate) : j+1 ≤ i := by
  by_contra! l
  have b := g.interior p (by omega) w.toCrossing rate
  linarith only [b,g.low,w.high]

theorem Border.separate (g : Border (orbit shortcut a x) j rate)
    (w : Border (orbit shortcut b x) k rate) (l : a < b) : a + (j+1) ≤ b := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l.le
  rw [shortcut_orbit_add] at w
  exact Nat.add_le_add_left (g.disjoint (by omega : 0 < r) w) a

theorem Border.short_input (g : Border x j rate) : x < 2^(j+21) := by
  have s : log cutoff = 20 * log 2 := by
    unfold cutoff
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow]
    norm_num
  have b := g.high
  unfold margin at b
  have t : log x < log ((2:ℝ)^(j+21)) := by
    rw [log_pow]
    push_cast
    have l : (rate.den:ℝ) ≤ rate.num := by exact_mod_cast rate.lower
    have d : (3:ℝ) ≤ rate.den := by exact_mod_cast rate.base
    have u : (0:ℝ) < rate.num := by exact_mod_cast rate.pos
    apply lt_of_mul_lt_mul_left _ u.le
    linarith only [b,congrArg (fun z : ℝ => (rate.num:ℝ)*z) s,
      mul_le_mul_of_nonneg_right l (mul_nonneg (Nat.cast_nonneg (α := ℝ) j) log_two_pos.le),
      mul_le_mul_of_nonneg_right (d.trans l) log_two_pos.le,log_two_pos]
  exact_mod_cast (Real.log_lt_log_iff (by exact_mod_cast g.pos) (by positivity)).mp t

theorem Border.recover (g : Border x j rate) (l : y < 2^(j+21))
    (e : ∀ i < j+21, itinerary x i = itinerary y i) : x = y :=
  (Marked.bounded_prefix g.short_input l).mp e

end
end ConjectureLab.Collatz.Carrier
