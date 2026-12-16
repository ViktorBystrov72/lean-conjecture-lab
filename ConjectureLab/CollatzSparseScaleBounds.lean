module

public import ConjectureLab.CollatzSparseScaleControl
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Run, return and first-visit consequences of the scale count

The cover may come from a theorem for fixed systems using the grid
argument or from a simultaneous theorem for all allowed systems.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive.Scale

open Finset HeightIncrements

noncomputable section

variable {x t p r m k d i y u : ℕ} {N : ℕ → ℕ} {U : ℝ}

/-- A scalar inequality uniform in the choice of group size. -/
def Allowance (N : ℕ → ℕ) (k : ℕ) (U : ℝ) : Prop := ∀ m : ℕ, 0 < m →
  U ≤ 15 + ((groupCount k m:ℝ)+1)*rate + 14*N m

/-- A single pair cannot trigger the exceptional test. -/
theorem empty_cover : Trigger 1 ∅ := by
  intro n d x t h px e gain
  have many := large_dimension e px gain
  omega

theorem Cover.path (f : Cover N) (pm : 0 < m) (px : 0 < x)
    (e : Path i d x t) (size : i ≤ k) :
    forward x t ≤ 12 + (groupCount k m:ℝ)*rate + 14*N m := by
  obtain ⟨E,card,h⟩ := f m pm
  exact forward_bound h card _ (size.trans (cover_count pm k)) px e

theorem Cover.time (f : Cover N) (pm : 0 < m) (px : 0 < x) (size : count x t ≤ k) :
    forward x t ≤ 12 + (groupCount k m:ℝ)*rate + 14*N m := by
  obtain ⟨d,e⟩ := Path.of_word x t
  exact f.path pm px e size

theorem Cover.near (f : Cover N) (pm : 0 < m) (px : 0 < x) (pp : 0 < p)
    (len : t+r=p) (size : count x t ≤ k)
    (fail : ¬Separated p r x (orbit shortcut t x) (oddSteps t x)) :
    returning p ≤ 15 + ((groupCount k m:ℝ)+1)*rate + 14*N m := by
  obtain ⟨d,e⟩ := Path.of_word x t
  obtain ⟨E,card,h⟩ := f m pm
  exact near_bound h card pm _ (size.trans (cover_count pm k)) px pp len e fail

theorem Cover.cyclic (f : Cover N) (pm : 0 < m) (px : 0 < x) (pp : 0 < p)
    (loop : orbit shortcut p x=x) (few : ABC.valleys p x ≤ k) :
    returning p ≤ 12 + (groupCount k m:ℝ)*rate + 14*N m := by
  obtain ⟨i,_,e,h⟩ := rotated px pp loop
  have den := zero_lt_one.trans_le (one_le_h e.pos)
  have cap : HeightIncrements.h (orbit shortcut i x) ≤ 5+16*bits p := small_height pp e.small.le
  have comp : 1 + (p:ℝ)/(5+16*bits p) ≤ 1 + (p:ℝ)/HeightIncrements.h (orbit shortcut i x) :=
    add_le_add_right (div_le_div_of_nonneg_left (Nat.cast_nonneg _) den cap) _
  have pos := den.trans_le cap
  exact (bits_mono (by positivity) comp).trans (f.time pm e.pos (e.pairs.le.trans (h.le.trans few)))

theorem Cover.clock (f : Cover N) (pm : 0 < m) (c : Delays.Clock x t d)
    (size : count x t ≤ k) :
    forward x (t+d) ≤ 13 + (groupCount k m:ℝ)*rate + 14*N m := by
  have dt : (d:ℝ) ≤ t := by
    exact_mod_cast (show d ≤ t by rw [← c.path.2]; exact oddSteps_le _ _)
  have den : 0 < h x := zero_lt_one.trans_le (one_le_h c.pos)
  have comp : 1 + ((↑(t+d):ℝ))/h x ≤ 2^1*(1 + (t:ℝ)/h x) := by
    push_cast
    field_simp
    linarith only [dt,den]
  have a := bits_mono (by positivity) comp
  rw [bits_product (by positivity) (by positivity),bits_two,Nat.cast_one] at a
  have b := f.time pm c.pos size
  unfold forward at b ⊢
  linarith only [a,b]

theorem Cover.segment (f : Cover N) (px : 0 < x) (e : Path i d x t)
    (few : i ≤ k) : Allowance N k (forward x t) := by
  intro m pm
  linarith only [f.path pm px e few,growth_lower]

theorem Cover.uncut (f : Cover N) (px : 0 < x) (size : count x t ≤ k) :
    Allowance N k (forward x t) := by
  intro m pm
  linarith only [f.time pm px size,growth_lower]

theorem Cover.first (f : Cover N) (c : Delays.Clock x t d) (size : count x t ≤ k) :
    Delays.Arrival x (t+d) ∧ Allowance N k (forward x (t+d)) := by
  refine ⟨c.first.2,?_⟩
  intro m pm
  linarith only [f.clock pm c size,growth_lower]

theorem Cover.failed (f : Cover N) (px : 0 < x) (pp : 0 < p)
    (len : t+r=p) (size : count x t ≤ k)
    (fail : ¬Separated p r x (orbit shortcut t x) (oddSteps t x)) :
    Allowance N k (returning p) := fun _ pm => f.near pm px pp len size fail

theorem Cover.loop (f : Cover N) (px : 0 < x) (pp : 0 < p)
    (close : orbit shortcut p x=x) (few : ABC.valleys p x ≤ k) :
    Allowance N k (returning p) := by
  intro m pm
  linarith only [f.cyclic pm px pp close few,growth_lower]

theorem Cover.record (f : Cover N) (a : Markers.Return p u x t r y) (b : Markers.Record p u)
    (few : count x t ≤ k) : Allowance N k (returning p) :=
  f.failed (record_pos a).1 (record_pos a).2 a.length few (record_failure a b)

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive.Scale
