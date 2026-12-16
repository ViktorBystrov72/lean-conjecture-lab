module

public import ConjectureLab.CollatzHeightLevels
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Folding above a floor on the 665 point grid

After removing the octave index, the grid coordinates for at most
665 inputs lie in an interval of width at most 664. The endpoint
comparison sets of any two such windows are nested.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns.Octave

open Finset Real

def level (m y : ℕ) := Nat.log 2 (y/m)

def row (m : ℕ) (Y T : ℕ → ℕ) (i : ℕ) := T i + level m (Y i)

def point (m : ℕ) (Y T : ℕ → ℕ) (i : ℕ) : ℤ :=
  1054*(i:ℤ)-665*row m Y T i

variable {m y i j l : ℕ} {Y T Z U : ℕ → ℕ}

theorem brackets (p : 0 < m) (h : m ≤ y) :
    2^level m y*m ≤ y ∧ y < 2^level m y*(2*m) := by
  have a : 1 ≤ y/m := (Nat.le_div_iff_mul_le p).mpr (by simpa using h)
  constructor
  · exact (Nat.le_div_iff_mul_le p).mp (Nat.pow_log_le_self 2 (by omega : y/m ≠ 0))
  have q := (Nat.div_lt_iff_lt_mul p).mp (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (y/m))
  rwa [pow_succ,Nat.mul_assoc] at q

theorem low_iff (p : 0 < m) (h : m ≤ y) : level m y = 0 ↔ y < 2*m := by
  obtain ⟨u,v⟩ := brackets p h
  constructor
  · intro e
    rwa [e,pow_zero,one_mul] at v
  intro t
  by_contra g
  have r : 2 ≤ 2^level m y :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ level m y)
  exact t.not_ge ((Nat.mul_le_mul_right m r).trans u)

theorem point_unique (u : i < 665) (v : j < 665)
    (d : (665:ℤ) ∣ point m Y T i - point m Y T j) : i = j := by
  have g : (665:ℤ) ∣ 1054*((i:ℤ)-j) := by
    obtain ⟨r,a⟩ := d
    refine ⟨r+row m Y T i-row m Y T j,?_⟩
    unfold point at a
    linarith only [a]
  obtain ⟨q,f⟩ := Int.dvd_of_dvd_mul_right_of_gcd_one g (by decide)
  omega

/-- A high run with the first and last entries of its window in the first octave. -/
structure Block (m l : ℕ) (Y T : ℕ → ℕ) : Prop where
  run : Run Y T
  base : 2^71 ≤ m
  floor : ∀ k, m ≤ orbit step k (Y 0)
  short : l ≤ 93
  first : Y 0 < 2*m
  last : Y l < 2*m

namespace Block

variable (a : Block m l Y T)
include a

theorem pos : 0 < m := by have := a.base; omega

theorem above (i : ℕ) : m ≤ Y i := by
  simpa only [(a.run.follow i).1] using a.floor (T i+i)

theorem start : level m (Y 0) = 0 := (low_iff a.pos (a.above 0)).mpr a.first

theorem finish : level m (Y l) = 0 := (low_iff a.pos (a.above l)).mpr a.last

theorem origin : row m Y T 0 = 0 := by rw [row,a.run.zero,a.start,zero_add]

theorem end_row : row m Y T l = T l := by rw [row,a.finish,add_zero]

private theorem locate (i : ℕ) (p : i < 665) :
    log m - 1/10000 ≤ log (Y 0) + point m Y T i*pitch ∧
    log (Y 0) + point m Y T i*pitch < log m + log 2 := by
  have h : High (2^71) (Y 0) (T i+i) := fun j _ => a.base.trans (a.floor j)
  have b := h.index_bound (a.run.follow i).2 p
  rw [(a.run.follow i).1] at b
  obtain ⟨u,v⟩ := brackets a.pos (a.above i)
  have p₁ : (0:ℝ) < m := Nat.cast_pos.mpr a.pos
  have p₂ : (0:ℝ) < Y i := Nat.cast_pos.mpr (a.pos.trans_le (a.above i))
  have f : (2:ℝ)^level m (Y i) * m ≤ Y i := by exact_mod_cast u
  have g : (Y i:ℝ) < 2^level m (Y i)*(2*(m:ℝ)) := by exact_mod_cast v
  have x := log_le_log (by positivity) f
  have z := log_lt_log p₂ g
  rw [log_mul (by positivity) (by positivity),log_pow] at x
  rw [log_mul (by positivity) (by positivity),log_pow,
    log_mul (by positivity) (by positivity)] at z
  unfold point row
  push_cast
  unfold pitch at *
  constructor <;> linarith only [b.1,b.2,x,z]

theorem width (u : i ≤ l) (v : j ≤ l) : point m Y T i - point m Y T j ≤ 664 := by
  have := a.short
  have p : i < 665 := by omega
  have q : j < 665 := by omega
  by_contra! e
  have g : point m Y T i - point m Y T j ≠ 665 := by
    intro r
    have t := point_unique p q (r ▸ dvd_refl (665:ℤ) :
      (665:ℤ) ∣ point m Y T i - point m Y T j)
    rw [t,sub_self] at r
    omega
  have t : (666:ℝ) ≤ (point m Y T i:ℝ) - point m Y T j := by
    exact_mod_cast (show 666 ≤ point m Y T i - point m Y T j by omega)
  have z := mul_le_mul_of_nonneg_right t
    (show 0 ≤ pitch from div_nonneg (log_nonneg (by norm_num)) (by norm_num))
  have v₁ := (a.locate i p).2
  have v₂ := (a.locate j q).1
  unfold pitch at *
  linarith only [v₁,v₂,z,log_two_gt_d9]

theorem grid (u : i ≤ l) (v : j ≤ l) :
    1054*i+665*row m Y T j ≤ 1054*j+665*row m Y T i+664 := by
  have r := a.width u v
  unfold point at r
  omega

theorem rises (u : i < l) :
    row m Y T i + 1 ≤ row m Y T (i+1) ∧ row m Y T (i+1) ≤ row m Y T i + 2 := by
  have z : i+1 ≤ l := u
  have v := a.grid u.le z
  have t := a.grid z u.le
  omega

end Block
end ConjectureLab.Collatz.Returns.Octave
