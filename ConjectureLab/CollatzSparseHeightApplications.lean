module

public import ConjectureLab.CollatzSparseHeightLeading
public import ConjectureLab.CollatzSparseHeightPieces
public import ConjectureLab.CollatzDelayCorrection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Effective bounds for cycles, record returns, predictors and clocks

The same rate applies to periodic covers with a partial final copy.
A predictor on at most l states needs l+1 in the denominator, since
the error itself can be prepended to the next correct stretch. The
number of genuine shortcut steps in a first visit is at most the
ordinary clock and at least half of it.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid

open HeightIncrements PeriodicJumps

noncomputable section

variable {k m n l x t u r p y d K : ℕ}

def forwardBits (l x t : ℕ) : ℝ := bits (1 + (t:ℝ)/(h x + l))

def returnBits (l p : ℕ) : ℝ := bits (1 + (p:ℝ)/((l:ℝ)+5+16*bits p))

theorem forwardBits_nonneg (l x t : ℕ) : 0 ≤ forwardBits l x t := by
  have hx := h_nonneg x
  exact bits_nonneg (le_add_of_nonneg_right (by positivity))

theorem returnBits_nonneg (l p : ℕ) : 0 ≤ returnBits l p := by
  by_cases pp : p=0
  · rw [returnBits,pp,Nat.cast_zero,zero_div,add_zero,bits_one]
  have a := bits_nonneg (show (1:ℝ) ≤ p by exact_mod_cast Nat.one_le_iff_ne_zero.mpr pp)
  exact bits_nonneg (le_add_of_nonneg_right (by positivity))

theorem clock_no_short (a : Delays.Clock x t d) (l : ℕ) : ¬Short l x t := by
  rintro ⟨i,j,pj,_,le,eq⟩
  exact a.distinct (show i < i+j by omega) le eq.symm

theorem EvertseFerretti.forward (ef : EvertseFerretti)
    (pl : 0 < l) (px : 0 < x) (e : Description l k x t) :
    Estimate k (forwardBits l x t) := by
  intro m pm
  unfold forwardBits
  linarith only [ef.description pm pl px e,slope_pos]

theorem EvertseFerretti.closed (ef : EvertseFerretti)
    (pl : 0 < l) (px : 0 < x) (pp : 0 < p) (len : t+r=p) (e : Description l k x t)
    (fail : ¬Separated p r x (orbit shortcut t x) (oddSteps t x)) :
    Estimate k (returnBits l p) :=
  fun _ pm => ef.translated_near pm pl px pp len e fail

theorem EvertseFerretti.pieces (ef : EvertseFerretti)
    (pl : 0 < l) (px : 0 < x) (e : Cover l k x t) (av : ¬Short l x t) :
    Estimate k (forwardBits l x t) :=
  ef.forward pl px (describe_periodic e px av)

theorem EvertseFerretti.runs (ef : EvertseFerretti) (px : 0 < x) (e : Blocks 1 k x t) :
    Estimate k (forwardBits 1 x t) :=
  ef.forward (by decide) px (e.describe (single_no_short px t))

theorem EvertseFerretti.escape (ef : EvertseFerretti) (pl : 0 < l)
    (px : 0 < x) (a : InjectiveOrbit x) (e : Cover l k x t) :
    Estimate k (forwardBits l x t) :=
  ef.pieces pl px e (injective_no_short a l t)

theorem lap_failure (a : Periods.Lap x p) :
    ¬Separated p 0 x (orbit shortcut p x) (oddSteps p x) := by
  rw [a.loop]
  simp only [Separated,pow_zero,one_mul]
  omega

theorem record_failure (a : Markers.Return p u x t r y) (b : Markers.Record p u) :
    ¬Separated p r x (orbit shortcut t x) (oddSteps t x) := by
  rw [a.segment.1,a.segment.2]
  rintro (h|h)
  · exact h.2.not_ge ((Nat.mul_le_mul_left (32*p^15) a.low.le).trans (Nat.le_add_right _ _))
  exact b.gap.not_ge h.1.le

theorem record_pos (a : Markers.Return p u x t r y) : 0 < x ∧ 0 < p := by
  have := a.length
  have := a.odd
  have := a.tail
  omega

/-- The covering pieces may include a partial last copy. -/
theorem EvertseFerretti.cycle (ef : EvertseFerretti) (pl : 0 < l)
    (a : Periods.Lap x p) (lt : l < p) (e : Cover l k x p) :
    Estimate k (returnBits l p) :=
  ef.closed pl a.pos a.long (r:=0) rfl
    (describe_periodic e a.pos (lap_no_short a lt)) (lap_failure a)

theorem EvertseFerretti.record (ef : EvertseFerretti) (pl : 0 < l)
    (a : Markers.Return p u x t r y) (b : Markers.Record p u) (e : Cover l k x t) :
    Estimate k (returnBits l p) :=
  ef.closed pl (record_pos a).1 (record_pos a).2 a.length
    (describe_periodic e (record_pos a).1 (return_no_short a b l)) (record_failure a b)

theorem EvertseFerretti.lag (ef : EvertseFerretti) (pl : 0 < l) (px : 0 < x)
    (av : ¬Short l x t) :
    Estimate ((breaks l x t).card+1) (forwardBits l x t) :=
  ef.forward pl px (lag_description pl px av)

theorem EvertseFerretti.cycle_lag (ef : EvertseFerretti) (pl : 0 < l)
    (a : Periods.Lap x p) (lt : l < p) :
    Estimate ((breaks l x p).card+1) (returnBits l p) :=
  ef.closed pl a.pos a.long (r:=0) rfl
    (lag_description pl a.pos (lap_no_short a lt)) (lap_failure a)

theorem EvertseFerretti.record_lag (ef : EvertseFerretti) (pl : 0 < l)
    (a : Markers.Return p u x t r y) (b : Markers.Record p u) :
    Estimate ((breaks l x t).card+1) (returnBits l p) :=
  ef.closed pl (record_pos a).1 (record_pos a).2 a.length
    (lag_description pl (record_pos a).1 (return_no_short a b l)) (record_failure a b)

variable {Q : Type} [Fintype Q]

theorem EvertseFerretti.prediction (ef : EvertseFerretti)
    (P : Predictor Q) (q : Q) (hi : Fintype.card Q ≤ l) (px : 0 < x) (av : ¬Short l x t) :
    Estimate ((P.errors q x t).card+1) (forwardBits (l+1) x t) :=
  ef.forward (Nat.succ_pos _) px (P.describe q hi px av)

theorem EvertseFerretti.cycle_errors (ef : EvertseFerretti)
    (P : Predictor Q) (q : Q) (hi : Fintype.card Q ≤ l) (a : Periods.Lap x p) (lt : l < p) :
    Estimate ((P.errors q x p).card+1) (returnBits (l+1) p) :=
  ef.closed (Nat.succ_pos _) a.pos a.long (r:=0) rfl
    (P.describe q hi a.pos (lap_no_short a lt)) (lap_failure a)

theorem EvertseFerretti.record_errors (ef : EvertseFerretti)
    (P : Predictor Q) (q : Q) (hi : Fintype.card Q ≤ l)
    (a : Markers.Return p u x t r y) (b : Markers.Record p u) :
    Estimate ((P.errors q x t).card+1) (returnBits (l+1) p) :=
  ef.closed (Nat.succ_pos _) (record_pos a).1 (record_pos a).2 a.length
    (P.describe q hi (record_pos a).1 (return_no_short a b l)) (record_failure a b)

/-- A possible extra terminal zero is paid for in l, keeping k equal
to the number of transitions of the jump certificate. -/
theorem jump_description (a : Found l k x t d) : Description (l+1) k x t := by
  have c := a.sound.1
  induction a with
  | @finish x n i px jump last zeros =>
    have av := clock_no_short c l
    by_cases le : i+2 ≤ n
    · have piece : Piece l x (i+2) :=
        jump.piece.fragment (a:=0) (by omega) (by simpa using le)
      obtain ⟨p,pp,pl,rep⟩ := piece.period
      exact ((rep.describe pp pl c.pos av).weaken (by omega : p ≤ l+1)).single
    · have eq : i+2=n+1 := by have := zeros.bound; omega
      obtain ⟨p,pp,pl,rep⟩ := jump.piece.period
      have u := rep.describe pp pl c.pos (fun h => av (h.extend (by omega)))
      rw [eq]
      exact ((u.weaken pl).append 1).single
  | @more x n k t d px jump live tail ih =>
    obtain ⟨p,pp,pl,rep⟩ := jump.piece.period
    have av : ¬Short l x n :=
      fun h => clock_no_short c l (h.extend (Nat.le_add_right _ _))
    have f := (rep.describe pp pl c.pos av).weaken (by omega : p ≤ l+1)
    rw [add_comm k 1]
    exact f.single.join (ih tail.sound.1)

theorem EvertseFerretti.first_description (ef : EvertseFerretti) (pl : 0 < l)
    (c : Delays.Clock x t d) (e : Description l k x t) :
    Estimate k (forwardBits l x (t+d)) := by
  have d_le : (d:ℝ) ≤ t := by
    exact_mod_cast (show d ≤ t by rw [← c.path.2]; exact oddSteps_le _ _)
  have hn := h_nonneg x
  have den : 0 < h x + l := by positivity
  have comp : 1 + ((↑(t+d):ℝ))/(h x + l) ≤ 2^1*(1 + (t:ℝ)/(h x + l)) := by
    push_cast
    field_simp
    linarith only [d_le,den]
  have a := bits_mono (by positivity) comp
  rw [bits_product (by positivity) (by positivity),bits_two,Nat.cast_one] at a
  intro m pm
  have b := ef.description pm pl c.pos e
  unfold forwardBits
  linarith only [a,b,slope_pos]

theorem EvertseFerretti.first_visit (ef : EvertseFerretti) (pl : 0 < l)
    (c : Delays.Clock x t d) (e : Cover l k x t) :
    Estimate k (forwardBits l x (t+d)) :=
  ef.first_description pl c (describe_periodic e c.pos (clock_no_short c l))

theorem EvertseFerretti.jump_clock (ef : EvertseFerretti) (e : Found l k x t d) :
    Delays.Arrival x (t+d) ∧ Estimate k (forwardBits (l+1) x (t+d)) :=
  ⟨e.sound.2.2,ef.first_description (Nat.succ_pos _) e.sound.1 (jump_description e)⟩

theorem EvertseFerretti.first_errors (ef : EvertseFerretti)
    (P : Predictor Q) (q : Q) (hi : Fintype.card Q ≤ l) (c : Delays.Clock x t d) :
    Estimate ((P.errors q x t).card+1) (forwardBits (l+1) x (t+d)) :=
  ef.first_description (Nat.succ_pos _) c (P.describe q hi c.pos (clock_no_short c l))

theorem EvertseFerretti.first_lag (ef : EvertseFerretti) (pl : 0 < l)
    (c : Delays.Clock x t d) :
    Estimate ((breaks l x t).card+1) (forwardBits l x (t+d)) :=
  ef.first_description pl c (lag_description pl c.pos (clock_no_short c l))

/-- A directly usable lower bound on the number of jumps. -/
theorem EvertseFerretti.jump_count (ef : EvertseFerretti) (e : Found l k x t d)
    (le : (2:ℝ)^n ≤ forwardBits (l+1) x (t+d)) :
    (↑(n - (65 + 20*Nat.clog 2 n) : ℕ):ℝ) * forwardBits (l+1) x (t+d) ≤
      8*slope*k :=
  (ef.jump_clock e).2.inverse le

theorem EvertseFerretti.cycle_count (ef : EvertseFerretti) (pl : 0 < l)
    (a : Periods.Lap x p) (lt : l < p) (e : Cover l k x p)
    (le : (2:ℝ)^n ≤ returnBits l p) :
    (↑(n - (65 + 20*Nat.clog 2 n) : ℕ):ℝ) * returnBits l p ≤ 8*slope*k :=
  (ef.cycle pl a lt e).inverse le

theorem EvertseFerretti.record_count (ef : EvertseFerretti) (pl : 0 < l)
    (a : Markers.Return p u x t r y) (b : Markers.Record p u) (e : Cover l k x t)
    (le : (2:ℝ)^n ≤ returnBits l p) :
    (↑(n - (65 + 20*Nat.clog 2 n) : ℕ):ℝ) * returnBits l p ≤ 8*slope*k :=
  (ef.record pl a b e).inverse le

end
end ConjectureLab.Collatz.Sparse.HeightGrid
