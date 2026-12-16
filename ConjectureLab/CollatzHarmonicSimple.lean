module

public import ConjectureLab.CollatzHarmonicUniform
public import ConjectureLab.CollatzResidueThreshold
public import ConjectureLab.CollatzMinimumHeights
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A weight gap on every simple prefix

The residue bound at a first visit to one and the high-segment
estimate give a uniform lower bound on a finite weight, also
for a simple prefix of a repeating orbit.
-/

@[expose] public section
namespace ConjectureLab.Collatz.OddMass

noncomputable section

open Finset Partners InverseMass ResidueBounds Delays Peaks

variable {x y t s d X k : ℕ}

def SimpleInputs (x t : ℕ) : Prop :=
  Set.InjOn (fun i => orbit shortcut i x) ↑(range t)

theorem first_simple (a : First y t x) : SimpleInputs x t := by
  intro i h j g e
  have hi := (mem_range.mp h).le
  have hj := (mem_range.mp g).le
  have r := a.shift hi
  change orbit shortcut i x = orbit shortcut j x at e
  rw [e] at r
  have := r.time (a.shift hj)
  omega

theorem simple_hit (a : SimpleInputs x t) (h : Clock x s d) :
    1/(4*x:ℝ) ≤ weight (oddSteps t x) x := by
  have l : t ≤ s+2 := by
    by_contra! b
    have e : orbit shortcut (s+2) x = orbit shortcut s x := by
      rw [shortcut_orbit_add,h.path.1]
      rfl
    have := a (mem_range.mpr b) (mem_range.mpr (show s < t by omega)) e
    omega
  have m : oddSteps t x ≤ d+1 := by
    apply (oddSteps_mono l x).trans
    rw [oddSteps_add,h.path.1,h.path.2]
    exact le_rfl
  apply le_trans _ ((weight_strict h.pos).antitone m)
  have p := h.pos
  have q : (2:ℝ)^s < 2*(x*3^d : ℝ) := by exact_mod_cast (integer_window h).2
  rw [weight_eq,h.later 1,Nat.cast_pow,Nat.cast_ofNat,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul,pow_succ (3:ℝ) d,pow_add,
    show (2:ℝ)^(2*1:ℕ) = 4 by norm_num]
  linarith only [q,show (0:ℝ) < x*3^d by positivity]

theorem simple_miss (p : 0 < x) (a : SimpleInputs x t) (m : ¬ReachesOne step x) :
    1/(4*x:ℝ) ≤ weight (oddSteps t x) x := by
  have r := high_bound (fun i _ => miss_large p m i) a
  have h := r.trans_lt (lt_of_le_of_lt
    (le_add_of_nonneg_right (Real.log_nonneg (by norm_num))) log_gap)
  have b := slope_pos t x
  have c := shortcut_positive p t
  have e : (orbit shortcut t x : ℝ) < 2 * x * slope t x := by
    apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) b.ne',Real.log_mul (by norm_num) (by positivity)]
    unfold errorTerm at h
    linarith only [h]
  have z : Path t (oddSteps t x) x (orbit shortcut t x) := ⟨rfl,rfl⟩
  rw [path_weight z,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  change _ ≤ slope t x * _
  linarith only [e,show (0:ℝ) < x * slope t x by positivity]

theorem simple_weight (p : 0 < x) (a : SimpleInputs x t) :
    1/(4*x:ℝ) ≤ weight (oddSteps t x) x := by
  by_cases h : ReachesOne step x
  · obtain ⟨s,d,c⟩ := exists_clock p h
    exact simple_hit a c
  exact simple_miss p a h

theorem escape_weight (p : 0 < x) (e : InjectiveOrbit x) (d : ℕ) :
    1/(4*x:ℝ) ≤ weight d x := by
  obtain ⟨t,rfl⟩ := odd_clock p d
  exact simple_weight p e.injOn

theorem path_survival (p : 0 < x) (a : Path t d x y) :
    survival x = weight d x * y * survival y := by
  have b := survival_balance.iterate x t
  rw [pow_one,pow_one,a.1,a.2] at b
  have py := (shortcut_positive p t).trans_eq a.1
  rw [path_weight a,div_mul_cancel₀ _ (by positivity),gain,div_mul_eq_mul_div,
      eq_div_iff (by positivity),mul_comm]
  exact b

theorem simple_error (p : 0 < x) (a : SimpleInputs x t) (h : Path t d x y) :
    1/(4*x*((y:ℝ)+1)) ≤ weight d x - survival x := by
  have b := simple_weight p a
  rw [h.2] at b
  have l := mul_le_mul_of_nonneg_left (survival_bounds y).2
    (mul_nonneg (weight_nonneg d x) (by positivity : (0:ℝ) ≤ y))
  rw [path_survival p h]
  apply le_trans _ (sub_le_sub (le_refl _) l)
  calc
    _ = (1/(4*x:ℝ))/((y:ℝ)+1) := by rw [div_div]
    _ ≤ weight d x / ((y:ℝ)+1) := div_le_div_of_nonneg_right b (by positivity)
    _ = _ := by field_simp; ring

end

end ConjectureLab.Collatz.OddMass
