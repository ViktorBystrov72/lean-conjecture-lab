module

public import ConjectureLab.CollatzLinearScanChord
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# An integer test inside a single interval of starts

Only x congruent to three modulo four with d/5 < x < d/2
need to be tested at depth d. The tested inequality would
give strict descent. Its universal validity is open.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace LinearScan

noncomputable section

open Finset Filter Partners Periods CycleRows OddMass Real

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}
variable {B M H : ℕ} {S : Finset ℕ}
variable {δ K : ℝ}
variable {P m : ℕ}

theorem near_height (p : 0 < x) (h : ∀ i, x ≤ orbit shortcut i x) (a : Near d x) :
    1039 * orbit grow d x < 1000 * 3^d*d := by
  have b := chord a.1 a.2
  have e : 1039/1000 < 3/2*log 2 := by linarith only [log_two_gt_d9]
  have z := mul_lt_mul_of_pos_right e
    (mul_pos (by positivity : (0:ℝ)<x) (exp_pos (d/(3*(x:ℝ)))))
  have f := mul_le_mul_of_nonneg_left b (by positivity : (0:ℝ) ≤ 3*x)
  rw [show (3:ℝ)*x*(2*(d/(3*(x:ℝ)))) = 2*d by field_simp] at f
  have g : 1039*((x:ℝ)*exp (d/(3*(x:ℝ)))) < 1000*(d:ℝ) := by linarith only [z,f]
  have u := mul_lt_mul_of_pos_left g (by positivity : (0:ℝ) < 3^d)
  have r : 1039*(orbit grow d x:ℝ) < 1000*3^d*d := by
    linarith only [u,image_bound p h d]
  exact_mod_cast r

theorem residue (p : 1 < x) (h : ∀ i, x ≤ orbit shortcut i x) : x%4 = 3 := by
  have a := h 1
  have b := h 2
  change x ≤ shortcut x at a
  change x ≤ shortcut (shortcut x) at b
  by_cases e : x%2=0
  · rw [shortcut,ite_eq_left e] at a
    omega
  by_contra m
  have t : shortcut x = (3*x+1)/2 := ite_eq_right e
  rw [t,shortcut,ite_eq_left (by omega)] at b
  omega

def StripTest (d : ℕ) := ∀ x < d, 2*x < d → d < 5*x → x%4 = 3 →
    1000*3^d*d ≤ 1039*orbit grow d x

theorem strip_drop (c : ∀ j ≥ 14, StripTest (2^j)) (l : 8192 ≤ x) :
    ∃ i, orbit shortcut i x < x := by
  by_contra! h
  have p : 0 < x := by omega
  obtain ⟨j,a⟩ := nearby p
  obtain ⟨b,g⟩ := a.interval p
  have u : 14 ≤ j := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (by
    rw [show (2:ℕ)^14=16384 by decide]
    omega)
  exact (near_height p h a).not_ge (c j u x (by omega) b g (residue (by omega) h))

theorem strip_sufficient (c : ∀ j ≥ 14, StripTest (2^j)) : CollatzConjecture := by
  intro x px
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    rcases lt_or_ge x 8192 with h|h
    · exact Tally.small_reaches px h
    obtain ⟨i,e⟩ := strip_drop c h
    exact reachesOne_of_shortcut_meeting (k := i) (l := 0) rfl
      (ih _ e (shortcut_positive px i))

theorem empty_strip (p : 0 < d) (e : Occupancy.scan d d = ∅) : StripTest d := by
  intro x hx _ _ a
  have l := (empty_iff p p).mp e x hx (by omega)
  rw [mul_assoc]
  omega

theorem empty_sufficient (h : ∀ j ≥ 14, Occupancy.scan (2^j) (2^j) = ∅) :
    CollatzConjecture :=
  strip_sufficient fun j l => empty_strip (Nat.two_pow_pos j) (h j l)

theorem peak_sufficient (h : ∀ j ≥ 14, peak (2^j) ≤ 1/(↑(2^j:ℕ):ℝ)) :
    CollatzConjecture :=
  empty_sufficient fun j l => (scan_empty (Nat.two_pow_pos j) (Nat.two_pow_pos j)).mpr (h j l)

end
end LinearScan
end ConjectureLab.Collatz
