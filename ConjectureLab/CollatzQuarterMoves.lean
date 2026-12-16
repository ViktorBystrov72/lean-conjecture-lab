module

public import ConjectureLab.CollatzQuarterShift
import Mathlib.Tactic.Linarith

/-!
# Fewest center changes when jump lengths are free

Each constraint belongs to a length-L window. A single landing
certifies all windows whose starting positions it skips. The common
upper endpoint can only decrease within a phase, and a forced change
in the other direction supplies a pair of incompatible windows.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Quarter

open Finset

noncomputable section

variable {x L s i j n k m : ℕ} {H C D B : ℝ}

/-- Window index i stands for the dates i+1 through i+L. -/
def Accept (x L : ℕ) (H : ℝ) (i : ℕ) (C : ℝ) :=
  Window x (i+1) (i+L) H C

def Clash (x L : ℕ) (H : ℝ) (i j : ℕ) :=
  ¬∃ D, Accept x L H i D ∧ Accept x L H j D

def Cap (x L : ℕ) (H : ℝ) (i : ℕ) (C : ℝ) :=
  Accept x L H i C ∧ ∀ D, Accept x L H i D → D ≤ C

theorem cap_exists (h : 0 ≤ H) (p : 0 < L) (x i : ℕ) :
    ∃ C, Cap x L H i C := by
  obtain ⟨a,ha,g⟩ := exists_max_image (Icc (i+1) (i+L)) (fun a => upper x a H)
    ⟨i+1,mem_Icc.mpr ⟨le_rfl,by omega⟩⟩
  have q := mul_nonneg h (weight_pos x a).le
  refine ⟨upper x a H,⟨a,ha,fits_bounds.mpr ⟨?_,le_rfl⟩⟩,?_⟩
  · unfold lower upper
    linarith only [q]
  rintro D ⟨b,hb,f⟩
  exact (fits_bounds.mp f).2.trans (g b hb)

theorem Accept.between (h : 3/5 ≤ H) (a : Accept x L H i B)
    (b : Accept x L H i D) (l : B ≤ C) (r : C ≤ D) : Accept x L H i C := by
  obtain ⟨j,m,f⟩ := a
  obtain ⟨k,n,g⟩ := b
  exact (window_iff h).mpr ⟨⟨j,m,(fits_bounds.mp f).1.trans l⟩,
    ⟨k,n,r.trans (fits_bounds.mp g).2⟩⟩

/-- Reducing a previous common price to a later window's upper
endpoint never loses a previous constraint. -/
theorem Cap.clip (h : 3/5 ≤ H) (p : 0 < L) (a : Cap x L H j B)
    (le : i ≤ j) (b : Accept x L H i D) : Accept x L H i (min D B) := by
  rcases le_total D B with l|l
  · rwa [min_eq_left l]
  rw [min_eq_right l]
  have v := mul_nonneg (show 0 ≤ H by linarith only [h]) (weight_pos x (i+1)).le
  have lo : lower x (i+1) H ≤ B := by
    have u := a.2 (level x (j+1)) ⟨j+1,mem_Icc.mpr ⟨le_rfl,by omega⟩,by
      rw [Fits,sub_self,abs_zero]
      exact mul_nonneg (by linarith only [h]) (weight_pos _ _).le⟩
    unfold lower
    linarith only [u,v,(increasing x).monotone (Nat.succ_le_succ le)]
  obtain ⟨k,m,f⟩ := b
  exact (window_iff h).mpr ⟨⟨i+1,mem_Icc.mpr ⟨le_rfl,by omega⟩,lo⟩,
    ⟨k,m,l.trans (fits_bounds.mp f).2⟩⟩

theorem window_clean (h : 3/5 ≤ H) (p : 0 < L) :
    Clean (Clash x L H) s n ↔ ∃ C, ∀ i, s ≤ i → i < n → Accept x L H i C := by
  constructor
  · intro f
    by_cases l : s < n
    · choose c g using cap_exists (by linarith only [h] : 0 ≤ H) p x
      obtain ⟨i,m,w⟩ := exists_min_image (Ico s n) c ⟨s,mem_Ico.mpr ⟨le_rfl,l⟩⟩
      obtain ⟨a,b⟩ := mem_Ico.mp m
      refine ⟨c i,fun j u v => ?_⟩
      have e : ∃ D, Accept x L H i D ∧ Accept x L H j D := by
        rcases lt_trichotomy i j with e|e|e
        · exact not_not.mp (f i j a e v)
        · subst j
          exact ⟨_,(g i).1,(g i).1⟩
        obtain ⟨D,r,t⟩ := not_not.mp (show ¬¬∃ D, Accept x L H j D ∧
          Accept x L H i D from f j i u e b)
        exact ⟨D,t,r⟩
      obtain ⟨D,r,t⟩ := e
      exact t.between h (g j).1 ((g i).2 D r) (w j (mem_Ico.mpr ⟨u,v⟩))
    exact ⟨0,fun i a b => False.elim (by omega)⟩
  rintro ⟨C,f⟩ i j a b v d
  exact d ⟨C,f i a (b.trans v),f j (a.trans b.le) v⟩

/-- The center serves the preceding windows. Window i attains its cap. -/
structure Active (x L : ℕ) (H : ℝ) (s j i : ℕ) (C : ℝ) : Prop where
  lo : s ≤ i
  hi : i < j
  cap : Cap x L H i C
  covers : ∀ a, s ≤ a → a < j → Accept x L H a C

theorem Active.forced (w : Active x L H s j i C) (h : 3/5 ≤ H)
    (g : Cap x L H j B) (miss : ¬Accept x L H j (min C B)) :
    Clash x L H i j := by
  rintro ⟨D,l,r⟩
  exact miss (r.between h g.1 (le_min (w.cap.2 D l) (g.2 D r)) (min_le_right _ _))

theorem Active.advance (w : Active x L H s j i C) (h : 3/5 ≤ H)
    (p : 0 < L) (g : Cap x L H j B) (l : j < k) (r : k ≤ j+L)
    (f : Fits x k H (min C B)) :
    Active x L H s k (if B < C then j else i) (min C B) := by
  refine ⟨?_,?_,?_,?_⟩
  · split
    · exact w.lo.trans w.hi.le
    exact w.lo
  · split
    · exact l
    exact w.hi.trans l
  · split
    next e => rwa [min_eq_right e.le]
    next e => rw [min_eq_left (le_of_not_gt e)]; exact w.cap
  intro a u v
  rcases lt_or_ge a j with q|q
  · exact g.clip h p q.le (w.covers _ u q)
  exact ⟨k,mem_Icc.mpr ⟨by omega,by omega⟩,f⟩

end
end ConjectureLab.Collatz.Quarter
