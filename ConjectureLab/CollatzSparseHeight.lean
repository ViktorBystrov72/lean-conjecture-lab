module

public import ConjectureLab.CollatzSparseHeightSource
public import ConjectureLab.CollatzSparseHeightGrowth

/-!
# Effective height bounds for Collatz segments

The only external theorem in the statements below is the explicit
rational, three-place interval theorem RationalIntervalTheorem. It is
a parameter. The specialization, treatment of exceptional subspaces,
dyadic counting, arithmetic, grouping and rate estimates are proved.

The description in MovingWords permits a short prefix and a short suffix
around every repeated pattern. Take side = 0 for ordinary powers. Each
first copy that occurs must change its source, even when the surrounding
trajectory otherwise contains a short repetition.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid

open HeightIncrements PeriodicJumps

noncomputable section

variable {l k m x t r p a d s n : ℕ} {c : ℝ}

/-- Concatenated patterns with a bound l for the period and a bound
side for each of the two short ends. The pattern count may be zero. -/
inductive MovingWords (l side : ℕ) : ℕ → ℕ → ℕ → Prop
  | nil (x : ℕ) : MovingWords l side 0 x 0
  | step {k x t i j p u : ℕ} (front : MovingWords l side k x t)
      (left : i ≤ side) (right : j ≤ side) (period : 0 < p) (short : p ≤ l)
      (powers : Power (orbit shortcut i (orbit shortcut t x)) p u)
      (moves : 0 < u → orbit shortcut p (orbit shortcut i (orbit shortcut t x)) ≠
        orbit shortcut i (orbit shortcut t x)) :
      MovingWords l side (k+1) x (t+(i+p*u+j))

theorem MovingWords.describe (e : MovingWords l s k x t) (px : 0 < x) :
    Description (l+2*s) k x t := by
  induction e with
  | nil => exact .nil _
  | @step k x t i j p u front left right period short powers moves ih =>
    have mid : Translated p (orbit shortcut i (orbit shortcut t x)) (p*u) := by
      rcases Nat.eq_zero_or_pos u with rfl|pos
      · rw [Nat.mul_zero]
        exact Translated.short (shortcut_positive (shortcut_positive px _) _) (Nat.zero_le _)
      exact powers.translate_moving period (moves pos)
    exact .step (ih px) ((mid.prepend.append j).weaken (by omega))

theorem RationalIntervalTheorem.intervals (ef : RationalIntervalTheorem) : Intervals :=
  ef.specialize.intervals

theorem RationalIntervalTheorem.exceptional (ef : RationalIntervalTheorem) (pk : 0 < k) :
    ∃ E : Finset ℕ, E.card ≤ scaleCount k ∧
      ∀ l : ℕ, 0 < l → Exceptional l k (threshold k l) E :=
  ef.specialize.exceptional pk

theorem RationalIntervalTheorem.pointwise (ef : RationalIntervalTheorem)
    (pm : 0 < m) (pl : 0 < l) (px : 0 < x) (e : MovingWords l s k x t) :
    bits (1 + (t:ℝ)/(h x + (l+2*s:ℕ))) ≤
      37 + 2*bits m + (groupCount k m:ℝ)*slope + overhead m :=
  ef.specialize.description pm (by omega) px (e.describe px)

theorem RationalIntervalTheorem.blocks (ef : RationalIntervalTheorem)
    (pm : 0 < m) (pl : 0 < l) (px : 0 < x) (e : Blocks l k x t) (av : ¬Short l x t) :
    bits (1 + (t:ℝ)/(h x + l)) ≤
      37 + 2*bits m + (groupCount k m:ℝ)*slope + overhead m :=
  ef.specialize.pointwise pm pl px e av

theorem RationalIntervalTheorem.fragments (ef : RationalIntervalTheorem)
    (pm : 0 < m) (pl : 0 < l) (px : 0 < x) (e : Cover l k x t) (av : ¬Short l x t) :
    bits (1 + (t:ℝ)/(h x + l)) ≤
      37 + 2*bits m + (groupCount k m:ℝ)*slope + overhead m :=
  ef.specialize.description pm pl px (describe_periodic e px av)

theorem RationalIntervalTheorem.near (ef : RationalIntervalTheorem)
    (pm : 0 < m) (pl : 0 < l) (px : 0 < x) (pp : 0 < p) (len : t+r=p)
    (e : Blocks l k x t) (allow : (¬Short l x t) ∨ 2*3^l < x)
    (fail : ¬Separated p r x (orbit shortcut t x) (oddSteps t x)) :
    bits (1 + (p:ℝ)/((l:ℝ)+5+16*bits p)) ≤
      39 + 2*bits m + ((groupCount k m:ℝ)+1)*slope + overhead m :=
  ef.specialize.near pm pl px pp len e allow fail

theorem RationalIntervalTheorem.polynomial (ef : RationalIntervalTheorem)
    (pd : 0 < d) (pl : 0 < l) (px : 0 < x) (pp : 0 < p) (len : t+r=p)
    (e : Description l k x t)
    (fail : ¬Separated p r x (orbit shortcut t x) (oddSteps t x)) :
    p^d ≤ polyConstant l d * 2^k :=
  ef.specialize.translated_polynomial pd pl px pp len e fail

theorem RationalIntervalTheorem.separation (ef : RationalIntervalTheorem)
    (pd : 0 < d) (pl : 0 < l) (px : 0 < x) (pp : 0 < p) (len : t+r=p)
    (e : Blocks l k x t) (allow : (¬Short l x t) ∨ 2*3^l < x)
    (long : polyConstant l d * 2^k < p^d) :
    Separated p r x (orbit shortcut t x) (oddSteps t x) :=
  ef.specialize.separation pd pl px pp len e allow long

theorem RationalIntervalTheorem.near_period (ef : RationalIntervalTheorem)
    (pd : 0 < d) (pl : 0 < l) (px : 0 < x) (pp : 0 < p) (len : t+r=p)
    (e : Blocks l k x t) (long : fullConstant l d * 2^k < p^d)
    (near : DyadicNear p r x (orbit shortcut t x)) :
    orbit shortcut t x = 2^r*x ∧ ∃ b, 0 < b ∧ b ≤ l ∧ orbit shortcut b x = x :=
  ef.specialize.near_period pd pl px pp len e long near

theorem RationalIntervalTheorem.finite_rate (ef : RationalIntervalTheorem)
    (pl : 0 < l) (px : 0 < x) (e : Description l k x t)
    (start : (2:ℝ)^n ≤ max (k:ℝ) (forwardBits l x t)) :
    (↑(n - (65 + 21*Nat.clog 2 n) : ℕ):ℝ)*forwardBits l x t ≤ 8*slope*k :=
  (ef.specialize.forward pl px e).rate (forwardBits_nonneg _ _ _) start

theorem RationalIntervalTheorem.finite_inverse (ef : RationalIntervalTheorem)
    (pl : 0 < l) (px : 0 < x) (pp : 0 < p) (len : t+r=p) (e : Description l k x t)
    (fail : ¬Separated p r x (orbit shortcut t x) (oddSteps t x))
    (start : (2:ℝ)^n ≤ returnBits l p) :
    (↑(n - (65 + 20*Nat.clog 2 n) : ℕ):ℝ)*returnBits l p ≤ 8*slope*k :=
  (ef.specialize.closed pl px pp len e fail).inverse start

theorem RationalIntervalTheorem.cycle_growth (ef : RationalIntervalTheorem)
    (pl : 0 < l) (lap : Periods.Lap x p) (lt : l < p) (cover : Cover l k x p)
    (hc : c < 1/(8*slope)) (long : lengthThreshold ((l:ℝ)+21) c ≤ p) :
    c*bits p*bits (bits p) ≤ k :=
  ef.specialize.cycle_growth pl lap lt cover hc long

theorem RationalIntervalTheorem.record_growth (ef : RationalIntervalTheorem)
    {u y : ℕ} (pl : 0 < l) (a : Markers.Return p u x t r y) (b : Markers.Record p u)
    (cover : Cover l k x t)
    (hc : c < 1/(8*slope)) (long : lengthThreshold ((l:ℝ)+21) c ≤ p) :
    c*bits p*bits (bits p) ≤ k :=
  ef.specialize.record_growth pl a b cover hc long

theorem RationalIntervalTheorem.escape_growth (ef : RationalIntervalTheorem)
    (pl : 0 < l) (px : 0 < x) (a : InjectiveOrbit x) (cover : Cover l k x t)
    (hc : c < 1/(8*slope)) (long : lengthThreshold (h x + l) c ≤ t) :
    c*bits t*bits (bits t) ≤ k :=
  ef.specialize.escape_growth pl px a cover hc long

theorem RationalIntervalTheorem.jump_clock (ef : RationalIntervalTheorem)
    (e : Found l k x t d) :
    Delays.Arrival x (t+d) ∧ Estimate k (forwardBits (l+1) x (t+d)) :=
  ef.specialize.jump_clock e

end
end ConjectureLab.Collatz.Sparse.HeightGrid
