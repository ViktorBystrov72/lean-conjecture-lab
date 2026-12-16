module

public import ConjectureLab.CollatzQuarterRestarts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Choosing a grid center without searching over the reals

The upper endpoint at radius min(H,3) never decreases. It can
be clipped at the smallest upper endpoint of an earlier grid row.
A new failure then identifies either a forced cut or a feasible
increase of the center, with no backward scan.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Quarter

noncomputable section

open Finset

variable {x i j b : ℕ} {H C R D A : ℝ} {s : Finset ℕ}

theorem upper_step (h : 0 ≤ R) (l : R ≤ 3) (x i : ℕ) :
    upper x i R ≤ upper x (i+1) R := by
  rw [upper,upper,(step x i).1]
  rcases (step x i).2 with f|f
  · rw [f]
    linarith only [mul_nonneg h (weight_pos x i).le,weight_pos x i]
  have e := congrArg (fun a => R*a) f
  linarith only [e,mul_le_mul_of_nonneg_right l (weight_pos x i).le]

theorem upper_mono (h : 0 ≤ R) (l : R ≤ 3) (x : ℕ) :
    Monotone (fun i => upper x i R) :=
  monotone_nat_of_le_succ (upper_step h l x)

def safe (x i : ℕ) (H : ℝ) := upper x i (min H 3)

theorem safe_mono (h : 0 ≤ H) (x : ℕ) : Monotone (fun i => safe x i H) :=
  upper_mono (le_min h (by norm_num)) (min_le_right _ _) x

theorem safe_bounds (h : 0 ≤ H) (x i : ℕ) :
    lower x i H ≤ safe x i H ∧ safe x i H ≤ upper x i H := by
  unfold safe lower upper
  have u := mul_le_mul_of_nonneg_right (min_le_left H 3) (weight_pos x i).le
  have v := mul_nonneg (le_min h (by norm_num : (0:ℝ) ≤ 3)) (weight_pos x i).le
  constructor <;> linarith only [u,v]

theorem miss_right (h : 0 ≤ H) (cap : C ≤ safe x i H)
    (miss : ¬ Fits x i H C) : C < lower x i H := by
  exact lt_of_not_ge fun g => miss (fits_bounds.mpr ⟨g,cap.trans (safe_bounds h x i).2⟩)

theorem small_radius (h : 0 ≤ H) (l : H ≤ 3) (first : b ∈ s)
    (order : ∀ i ∈ s, b ≤ i) :
    (∃ C, ∀ i ∈ s, Fits x i H C) ↔ ∀ i ∈ s, Fits x i H (upper x b H) := by
  refine ⟨?_,fun p => ⟨_,p⟩⟩
  rintro ⟨C,g⟩ i hi
  exact fits_bounds.mpr ⟨(fits_bounds.mp (g i hi)).1.trans (fits_bounds.mp (g b first)).2,
    upper_mono h l x (order i hi)⟩

/-- The recursive state before a test records one common center C and
the smallest upper endpoint A, attained by a previous row. -/
structure Session (x : ℕ) (s : Finset ℕ) (H C A : ℝ) : Prop where
  fit : ∀ i ∈ s, Fits x i H C
  least : ∀ i ∈ s, A ≤ upper x i H
  attained : ∃ i ∈ s, upper x i H = A

theorem start (h : 0 ≤ H) (x i : ℕ) :
    Session x {i} H (safe x i H) (upper x i H) := by
  exact ⟨by simpa using (fits_bounds.mpr (safe_bounds h x i)),
    by simp,⟨i,by simp,rfl⟩⟩

theorem Session.price (p : Session x s H C A)
    (g : ∀ i ∈ s, Fits x i H D) : D ≤ A := by
  obtain ⟨i,m,e⟩ := p.attained
  exact (fits_bounds.mp (g i m)).2.trans_eq e

theorem Session.forced (p : Session x s H C A) (bad : A < lower x j H) :
    ¬∃ D, ∀ i ∈ insert j s, Fits x i H D := by
  rintro ⟨D,g⟩
  have e := p.price (fun i hi => g i (mem_insert_of_mem hi))
  exact bad.not_ge ((fits_bounds.mp (g j (mem_insert_self j s))).1.trans e)

theorem Session.extend (p : Session x s H C A) (h : 0 ≤ H)
    (cap : C ≤ safe x j H) (ok : lower x j H ≤ A) :
    Session x (insert j s) H (if C < lower x j H then min A (safe x j H) else C)
      (min A (upper x j H)) := by
  have c := p.price p.fit
  have l := safe_bounds h x j
  refine ⟨?_,?_,?_⟩
  · intro i m
    apply fits_bounds.mpr
    split
    next lt =>
      rcases mem_insert.mp m with rfl|b
      · exact ⟨le_min ok l.1,(min_le_right _ _).trans l.2⟩
      exact ⟨(fits_bounds.mp (p.fit i b)).1.trans (le_min c cap),
        (min_le_left _ _).trans (p.least _ b)⟩
    next ge =>
      rcases mem_insert.mp m with rfl|b
      · exact ⟨le_of_not_gt ge,cap.trans l.2⟩
      exact fits_bounds.mp (p.fit i b)
  · intro i m
    rcases mem_insert.mp m with rfl|b
    · exact min_le_right _ _
    exact (min_le_left _ _).trans (p.least _ b)
  rcases le_total A (upper x j H) with a|a
  · obtain ⟨i,m,e⟩ := p.attained
    exact ⟨i,mem_insert_of_mem m,e.trans (min_eq_left a).symm⟩
  exact ⟨j,mem_insert_self j s,(min_eq_right a).symm⟩

theorem Session.next_iff (p : Session x s H C A) (h : 0 ≤ H)
    (cap : C ≤ safe x j H) :
    (∃ D, ∀ i ∈ insert j s, Fits x i H D) ↔ lower x j H ≤ A := by
  refine ⟨fun g => le_of_not_gt fun e => p.forced e g,?_⟩
  intro ok
  exact ⟨_,(p.extend h cap ok).fit⟩

/-- At a larger test radius, a miss relative to the shifted anchor
forces a multiplicative gain if a common center was possible. -/
theorem shifted_gain (h : 0 ≤ R) (le : b ≤ i) (l : Fits x b H C)
    (r : Fits x i H C) (bad : ¬Fits x i R (safe x b R)) :
    (R-H)*weight x i < (H-min R 3)*weight x b := by
  have a := miss_right h (safe_mono h x le) bad
  unfold safe upper lower at a
  linarith only [a,l.bound r]

end
end ConjectureLab.Collatz.Quarter
