module

public import ConjectureLab.CollatzHeightRanks
public import ConjectureLab.CollatzHeightRun
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Folding odd heights into a single octave

For a ceiling M, multiply each y ≤ M by the unique power of two
taking it to (M/2,M]. The exponent is its level. The log grid of
the folded values has the same residues as the original grid.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns

open Finset Real

variable {M y i j n : ℕ} {Y T : ℕ → ℕ}

def tier (M y : ℕ) := Nat.log 2 (M/y)

def folded (M y : ℕ) := 2^(tier M y)*y

theorem tier_zero (h : M < y) : tier M y = 0 := by
  rw [tier,Nat.div_eq_of_lt h,Nat.log_zero_right]

theorem folded_bounds (p : 0 < y) (h : y ≤ M) :
    folded M y ≤ M ∧ M < 2*folded M y := by
  have a : 1 ≤ M/y := (Nat.le_div_iff_mul_le p).mpr (by simpa using h)
  constructor
  · exact (Nat.le_div_iff_mul_le p).mp (Nat.pow_log_le_self 2 (by omega : M/y ≠ 0))
  have q := (Nat.div_lt_iff_lt_mul p).mp (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (M/y))
  rwa [pow_succ',Nat.mul_assoc] at q

theorem log_folded (M : ℕ) (p : 0 < y) :
    log (folded M y) = log y + tier M y * log 2 := by
  unfold folded
  push_cast
  rw [log_mul (by positivity) (by positivity),log_pow,add_comm]

def tick (M : ℕ) (Y T : ℕ → ℕ) (i : ℕ) : ℤ :=
  1054*(i:ℤ) - 665*T i + 665*tier M (Y i)

theorem tick_unique (u : i < 665) (v : j < 665)
    (d : (665:ℤ) ∣ tick M Y T i - tick M Y T j) : i = j := by
  have g : (665:ℤ) ∣ 1054*((i:ℤ)-j) := by
    obtain ⟨r,a⟩ := d
    refine ⟨r+T i-T j-tier M (Y i)+tier M (Y j),?_⟩
    unfold tick at a
    linarith only [a]
  obtain ⟨q,f⟩ := Int.dvd_of_dvd_mul_right_of_gcd_one g (by decide)
  omega

theorem Run.high_shift (r : Run Y T) (h : ∀ k, 2^71 ≤ orbit step k (Y 0)) (s k : ℕ) :
    2^71 ≤ orbit step k (Y (s+0)) := by
  rw [add_zero,← (r.follow s).1,← travel]
  exact h _

theorem Run.high_value (r : Run Y T) (h : ∀ k, 2^71 ≤ orbit step k (Y 0)) (i : ℕ) :
    10000 ≤ Y i := by
  rw [← (r.follow i).1]
  exact (by decide : 10000 ≤ 2^71).trans (h _)

theorem Run.folded_grid (r : Run Y T) (h : ∀ k, 2^71 ≤ orbit step k (Y 0))
    (M : ℕ) (u : i < 665) (v : j < 665) :
    ((tick M Y T i:ℝ) - tick M Y T j)*pitch ≤
      log (folded M (Y i)) - log (folded M (Y j)) + 1/10000 := by
  have bound (i : ℕ) (l : i < 665) :
      log (Y 0) + tick M Y T i*pitch ≤ log (folded M (Y i)) ∧
      log (folded M (Y i)) ≤ log (Y 0) + tick M Y T i*pitch + 1/10000 := by
    have a : High (2^71) (Y 0) (T i+i) := fun k _ => h k
    have b := a.index_bound (r.follow i).2 l
    rw [(r.follow i).1] at b
    rw [log_folded M (by have := r.odd i; omega)]
    unfold tick
    push_cast
    unfold pitch at *
    constructor <;> linarith only [b.1,b.2]
  linarith only [(bound i u).1,(bound j v).2]

theorem Run.folded_gridded (r : Run Y T) (h : ∀ k, 2^71 ≤ orbit step k (Y 0)) (M : ℕ) :
    Gridded (fun i => log (folded M (Y i))) :=
  ⟨tick M Y T,fun _ u _ v => tick_unique u v,
    fun _ u _ v => r.folded_grid h M u v⟩

end ConjectureLab.Collatz.Returns
