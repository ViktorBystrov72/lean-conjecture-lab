module

public import ConjectureLab.CollatzQuarterCenter
import Mathlib.Tactic.Linarith

/-!
# Searching for a common center with variable jump lengths

At radius at least three fifths, the intervals of admissible centers
at two consecutive dates overlap. A missed window certifies a strict
search direction from just its last point. The simultaneous criterion
for any finite collection of consecutive windows is pairwise.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Quarter

open Finset

noncomputable section

variable {x i j k t L : ℕ} {H C D : ℝ}

def lower (x i : ℕ) (H : ℝ) := level x i - H * weight x i
def upper (x i : ℕ) (H : ℝ) := level x i + H * weight x i

theorem fits_bounds : Fits x i H C ↔ lower x i H ≤ C ∧ C ≤ upper x i H := by
  rw [Fits,abs_le,lower,upper]
  constructor <;> rintro ⟨l,r⟩ <;> constructor <;> linarith only [l,r]

theorem overlap (h : 3/5 ≤ H) (x i : ℕ) :
    lower x (i+1) H ≤ upper x i H := by
  rw [lower,upper,(step x i).1]
  have a := mul_le_mul_of_nonneg_right h (weight_pos x i).le
  have b := mul_le_mul_of_nonneg_right h (weight_pos x (i+1)).le
  rcases (step x i).2 with g|g <;> linarith only [a,b,g,(weight_pos x i)]

/-- A window is a closed interval of integer dates. -/
def Window (x i j : ℕ) (H C : ℝ) :=
  ∃ k ∈ Icc i j, Fits x k H C

theorem miss_side (h : 3/5 ≤ H) (le : i ≤ j) (miss : ¬Window x i j H C) :
    (∀ k ∈ Icc i j, upper x k H < C) ∨
    (∀ k ∈ Icc i j, C < lower x k H) := by
  have hH : 0 ≤ H := by linarith only [h]
  have bad (k : ℕ) (l : i ≤ k) (r : k ≤ j) :
      upper x k H < C ∨ C < lower x k H := by
    by_contra! g
    exact miss ⟨k,mem_Icc.mpr ⟨l,r⟩,fits_bounds.mpr ⟨g.2,g.1⟩⟩
  rcases bad i le_rfl le with a|a
  · left
    intro k m
    obtain ⟨l,r⟩ := mem_Icc.mp m
    clear m
    induction k, l using Nat.le_induction with
    | base => exact a
    | succ k l ih =>
      exact (bad (k+1) (by omega) r).resolve_right
        (not_lt_of_ge ((overlap h x k).trans (ih (by omega)).le))
  right
  intro k m
  obtain ⟨l,r⟩ := mem_Icc.mp m
  apply (bad k l r).resolve_left
  unfold lower at a
  unfold upper
  linarith only [a,(increasing x).monotone l,
    mul_nonneg hH (weight_pos x i).le,mul_nonneg hH (weight_pos x k).le]

/-- All successful centers are strictly on the indicated side of C.
The last test uses only the state at the right endpoint. -/
theorem direction (h : 3/5 ≤ H) (miss : ¬Window x i j H C)
    (ok : Window x i j H D) :
    (level x j < C ∧ D < C) ∨ (C < level x j ∧ C < D) := by
  obtain ⟨k,m,f⟩ := ok
  have b := fits_bounds.mp f
  obtain ⟨l,r⟩ := mem_Icc.mp m
  have le := l.trans r
  have e : j ∈ Icc i j := mem_Icc.mpr ⟨le,le_rfl⟩
  have z := mul_nonneg (by linarith only [h] : 0 ≤ H) (weight_pos x j).le
  rcases miss_side h le miss with a|a
  · have v := a j e
    unfold upper at v
    exact Or.inl ⟨by linarith only [v,z],b.2.trans_lt (a k m)⟩
  have v := a j e
  unfold lower at v
  exact Or.inr ⟨by linarith only [v,z],(a k m).trans_le b.1⟩

theorem window_iff (h : 3/5 ≤ H) :
    Window x i j H C ↔ (∃ k ∈ Icc i j, lower x k H ≤ C) ∧
      (∃ k ∈ Icc i j, C ≤ upper x k H) := by
  constructor
  · rintro ⟨k,m,f⟩
    exact ⟨⟨k,m,(fits_bounds.mp f).1⟩,⟨k,m,(fits_bounds.mp f).2⟩⟩
  rintro ⟨⟨a,m,l⟩,⟨b,n,r⟩⟩
  by_contra e
  have u := mem_Icc.mp m
  rcases miss_side h (u.1.trans u.2) e with f|f
  · exact (f b n).not_ge r
  exact (f a m).not_ge l

/-- Every length-L window strictly between zero and t has a listed date. -/
def Covered (x L t : ℕ) (H C : ℝ) :=
  ∀ i, i + L < t → Window x (i+1) (i+L) H C

theorem common_iff (h : 3/5 ≤ H) (p : 0 < L) :
    (∃ C, Covered x L t H C) ↔
    ∀ i, i+L < t → ∀ j, j+L < t →
      ∃ a ∈ Icc (i+1) (i+L), ∃ b ∈ Icc (j+1) (j+L),
        lower x b H ≤ upper x a H := by
  constructor
  · rintro ⟨c,f⟩ i e j g
    obtain ⟨a,ma,u⟩ := ((window_iff h).mp (f i e)).2
    obtain ⟨b,mb,l⟩ := ((window_iff h).mp (f j g)).1
    exact ⟨a,ma,b,mb,l.trans u⟩
  intro f
  have ex (i : ℕ) : ∃ k ∈ Icc (i+1) (i+L),
      ∀ a ∈ Icc (i+1) (i+L), lower x k H ≤ lower x a H :=
    exists_min_image _ (fun k => lower x k H)
      ⟨i+1,mem_Icc.mpr ⟨le_rfl,by omega⟩⟩
  choose k m best using ex
  by_cases e : L < t
  · obtain ⟨j,mj,g⟩ := exists_max_image (range (t-L))
      (fun i => lower x (k i) H) ⟨0,mem_range.mpr (by omega)⟩
    have lt := mem_range.mp mj
    refine ⟨lower x (k j) H,fun i l => (window_iff h).mpr ?_⟩
    obtain ⟨a,ma,b,mb,v⟩ := f i l j (by omega)
    exact ⟨⟨k i,m i,g i (mem_range.mpr (by omega))⟩,
      ⟨a,ma,(best j b mb).trans v⟩⟩
  exact ⟨0,fun i l => False.elim (by omega)⟩

end
end ConjectureLab.Collatz.Quarter
