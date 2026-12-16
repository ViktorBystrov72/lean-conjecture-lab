module

public import ConjectureLab.CollatzSparsePositiveGroups
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Bounds with the actual number of pairs

The statements from the interval input do not require a supplied
partition. The proofs use only the count of internal even-to-odd
edges in the true part of the trajectory.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive

open HeightIncrements

noncomputable section

variable {t m x p k r d u y : ℕ}

def forward (x t : ℕ) : ℝ := bits (1 + (t:ℝ)/h x)
def returning (p : ℕ) : ℝ := bits (1 + (p:ℝ)/(5+16*bits p))

theorem forward_nonneg (x t : ℕ) : 0 ≤ forward x t := by
  have hx := h_nonneg x
  exact bits_nonneg (le_add_of_nonneg_right (by positivity))

theorem returning_nonneg (p : ℕ) : 0 ≤ returning p := by
  simpa only [returnBits,returning,Nat.cast_zero,zero_add] using returnBits_nonneg 0 p

def Bound (k : ℕ) (U : ℝ) : Prop :=
  ∀ m : ℕ, 0 < m →
    U ≤ 15 + ((groupCount k m:ℝ)+1)*slope + cost m

theorem factor_bits {v : ℝ} (pv : 0 < v) (m c g : ℕ)
    (le : v ≤ 2^c * HeightIncrements.factor m g (scales m)) :
    bits v ≤ c + g*slope + cost m := by
  apply (bits_mono pv le).trans_eq
  rw [HeightIncrements.factor,cost_eq,bits_product (by positivity) (by positivity),
    bits_product (by positivity) (by positivity),bits_two,bits_two,bits_pow]
  unfold slope
  ring

theorem time (input : IntervalInput) (pm : 0 < m) (px : 0 < x) (size : count x t ≤ k) :
    forward x t ≤ 12 + (groupCount k m:ℝ)*slope + cost m := by
  obtain ⟨d,f⟩ := Path.of_word x t
  obtain ⟨E,card,bad⟩ := exceptional input m
  have pn := h_nonneg x
  have h := factor_bits (by positivity) m 12 _
    (bad.forward card _ (size.trans (cover_count pm k)) px f)
  simpa only [forward,Nat.cast_ofNat] using h

theorem near (input : IntervalInput) (pm : 0 < m) (px : 0 < x) (pp : 0 < p)
    (len : t+r=p) (size : count x t ≤ k)
    (fail : ¬Separated p r x (orbit shortcut t x) (oddSteps t x)) :
    returning p ≤ 15 + ((groupCount k m:ℝ)+1)*slope + cost m := by
  obtain ⟨d,f⟩ := Path.of_word x t
  obtain ⟨E,card,bad⟩ := exceptional input m
  have pn := bits_nonneg (show (1:ℝ) ≤ p by exact_mod_cast pp)
  have h := factor_bits (by positivity) m 15 _
    (bad.near card pm _ (size.trans (cover_count pm k)) px pp len f fail)
  simpa only [returning,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one] using h

theorem clock (input : IntervalInput) (pm : 0 < m) (c : Delays.Clock x t d)
    (size : count x t ≤ k) :
    forward x (t+d) ≤ 13 + (groupCount k m:ℝ)*slope + cost m := by
  have dt : (d:ℝ) ≤ t := by
    exact_mod_cast (show d ≤ t by rw [← c.path.2]; exact oddSteps_le _ _)
  have den : 0 < h x := zero_lt_one.trans_le (one_le_h c.pos)
  have comp : 1 + ((↑(t+d):ℝ))/h x ≤ 2^1*(1 + (t:ℝ)/h x) := by
    push_cast
    field_simp
    linarith only [dt,den]
  have a := bits_mono (by positivity) comp
  rw [bits_product (by positivity) (by positivity),bits_two,Nat.cast_one] at a
  have b := time input pm c.pos size
  unfold forward at b ⊢
  linarith only [a,b]

theorem uncut (input : IntervalInput) (px : 0 < x) (t : ℕ) :
    Bound (count x t) (forward x t) := by
  intro m pm
  linarith only [time input pm px (le_refl (count x t)),slope_pos]

theorem first (input : IntervalInput) (c : Delays.Clock x t d) :
    Delays.Arrival x (t+d) ∧ Bound (count x t) (forward x (t+d)) := by
  refine ⟨c.first.2,?_⟩
  intro m pm
  linarith only [clock input pm c le_rfl,slope_pos]

theorem failed (input : IntervalInput) (px : 0 < x) (pp : 0 < p)
    (len : t+r=p) (fail : ¬Separated p r x (orbit shortcut t x) (oddSteps t x)) :
    Bound (count x t) (returning p) :=
  fun _ pm => near input pm px pp len le_rfl fail

theorem loop (input : IntervalInput) (px : 0 < x) (pp : 0 < p) (hit : orbit shortcut p x = x) :
    Bound (count x p) (returning p) := by
  apply failed input px pp (r:=0) rfl
  rw [hit]
  simp only [Separated,pow_zero,one_mul]
  omega

theorem record (input : IntervalInput) (a : Markers.Return p u x t r y) (b : Markers.Record p u) :
    Bound (count x t) (returning p) :=
  failed input (record_pos a).1 (record_pos a).2 a.length (record_failure a b)

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive
