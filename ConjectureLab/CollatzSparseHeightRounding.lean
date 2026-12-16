module

public import ConjectureLab.CollatzSparseHeightCounts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Rounding the normalized counts and constructing a grid witness

Rounding is done in the two separate lists of cumulative even and
odd counts, with a mesh determined by the selected mode. The denser
list can use a finer alphabet without changing the scale parameter.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid

open Finset Real

noncomputable section

variable {n R j l t K x : ℕ}

section
variable {a c : ℝ}

def tick (n R : ℕ) (a : ℝ) (j : ℕ) := ⌊(n:ℝ)*j/(R*a)⌋₊

theorem tick_mono (n R : ℕ) (pa : 0 < a) : Monotone (tick n R a) := by
  intro i j ij
  exact Nat.floor_mono (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by exact_mod_cast ij : (i:ℝ) ≤ j)
      (Nat.cast_nonneg (α:=ℝ) n)) (by positivity))

theorem tick_lower (pr : 0 < R) (pa : 0 < a) (n j : ℕ) :
    (tick n R a j:ℝ)*(R*a) ≤ (n:ℝ)*j := by
  apply (le_div_iff₀ (by positivity : (0:ℝ)<R*a)).mp
  exact Nat.floor_le (by positivity)

theorem tick_limit (pr : 0 < R) (pa : 0 < a) (n : ℕ) (le : (j:ℝ) ≤ R*c) :
    a * (tick n R a j:ℝ) ≤ (n:ℝ)*c := by
  apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ)<R)).mp
  linarith only [tick_lower pr pa n j,mul_le_mul_of_nonneg_left le (Nat.cast_nonneg (α:=ℝ) n)]

theorem tick_bounds (pn : 0 < n) (pr : 0 < R) (pa : 0 < a) (j : ℕ) :
    R * (a * (tick n R a j:ℝ) / n) ≤ j ∧
      (j:ℝ) ≤ R * (a * (tick n R a j:ℝ) / n + a/n) := by
  have lo := tick_lower pr pa n j
  have hi : (n:ℝ)*j < ((tick n R a j:ℝ)+1)*(R*a) :=
    (div_lt_iff₀ (by positivity : (0:ℝ)<R*a)).mp (Nat.lt_floor_add_one _)
  have pos : (0:ℝ) < n := by positivity
  rw [← mul_div_assoc,← add_div,← mul_div_assoc,div_le_iff₀ pos,le_div_iff₀ pos]
  constructor <;> linarith only [lo,hi]

end

namespace Mode

theorem e_bound (u : Mode) (le : a u * (j:ℝ) ≤ (n:ℝ)*eLim u) : j ≤ eSize n u := by
  cases u with
  | inl i =>
    rw [a,eLim] at le
    have b : 7*(j:ℝ) ≤ 4*n := (mul_le_mul_iff_right₀ (even_pos i)).mp (by linarith only [le])
    have h : 7*j ≤ 4*n := by exact_mod_cast b
    rw [eSize]
    omega
  | inr z =>
    cases z
    · rw [a,eLim] at le
      have h : 3*j ≤ 8*n := by exact_mod_cast (show 3*(j:ℝ) ≤ 8*n by linarith only [le])
      rw [eSize]
      omega
    rw [a,eLim] at le
    have h : 3*j ≤ 4*n := by exact_mod_cast (show 3*(j:ℝ) ≤ 4*n by linarith only [le])
    rw [eSize]
    omega

theorem o_bound (u : Mode) (le : b u * (j:ℝ) ≤ (n:ℝ)*oLim u) : j ≤ oSize n u := by
  cases u with
  | inl i =>
    rw [b,oLim] at le
    have bd : 2*(j:ℝ) ≤ 15*n := (mul_le_mul_iff_right₀ (odd_pos i)).mp (by linarith only [le])
    have h : 2*j ≤ 15*n := by exact_mod_cast bd
    rw [oSize]
    omega
  | inr z =>
    cases z
    · rw [b,oLim] at le
      have h : 3*j ≤ 4*n := by exact_mod_cast (show 3*(j:ℝ) ≤ 4*n by linarith only [le])
      rw [oSize]
      omega
    rw [b,oLim] at le
    have h : 3*j ≤ 8*n := by exact_mod_cast (show 3*(j:ℝ) ≤ 8*n by linarith only [le])
    rw [oSize]
    omega

/-- A grid can depend on a mode and a pair of integer lists only. -/
def grid (pn : 0 < n) (u : Mode) (p : (Fin n → ℕ) × (Fin n → ℕ)) : Grid n where
  first := ⟨0,pn⟩
  A := fun i => a u * (p.1 i:ℝ) / n
  B := fun i => b u * (p.2 i:ℝ) / n
  a := a u
  b := b u
  c := c u
  d := 1-1/2048

end Mode

namespace Packet

variable (w : Packet K l x t n R) (u : Mode)

def rounded : (Fin n → ℕ) × (Fin n → ℕ) :=
  (fun i => tick n R (Mode.a u) (w.E i),fun i => tick n R (Mode.b u) (w.O i))

theorem rounded_mem (fit : w.Fits u) : w.rounded u ∈ Mode.pairs n u := by
  apply mem_product.mpr
  exact ⟨lists_mem ((tick_mono n R (Mode.a_pos u)).comp w.even_mono)
    (fun i => Mode.e_bound u (tick_limit w.rpos (Mode.a_pos u) n (fit.evens i))),
    lists_mem ((tick_mono n R (Mode.b_pos u)).comp w.odd_mono)
    (fun i => Mode.o_bound u (tick_limit w.rpos (Mode.b_pos u) n (fit.odds i)))⟩

def profile : Grid n := Mode.grid w.pos u (w.rounded u)

theorem even_bounds (i : Fin n) :
    R * (w.profile u).A i ≤ w.E i ∧
      (w.E i:ℝ) ≤ R * ((w.profile u).A i + (w.profile u).a/n) :=
  tick_bounds w.pos w.rpos (Mode.a_pos u) _

theorem odd_bounds (i : Fin n) :
    R * (w.profile u).B i ≤ w.O i ∧
      (w.O i:ℝ) ≤ R * ((w.profile u).B i + (w.profile u).b/n) :=
  tick_bounds w.pos w.rpos (Mode.b_pos u) _

theorem valid (fit : w.Fits u) : (w.profile u).Valid := by
  have first := w.start ⟨0,w.pos⟩ rfl
  have pa := Mode.a_pos u
  have pb := Mode.b_pos u
  refine ⟨fit.dimension,?_,?_,?_,?_,?_,⟨fit.cost,(Mode.c_cap u).trans (by norm_num)⟩,
    ⟨by change 0 ≤ (1:ℝ)-1/2048; norm_num,by change (1:ℝ)-1/2048 ≤ 1; norm_num⟩,Mode.balance u⟩
  · simp [profile,Mode.grid,rounded,first.1,tick]
  · simp [profile,Mode.grid,rounded,first.2,tick]
  · intro i
    simp only [profile,Mode.grid]
    positivity
  · intro i
    simp only [profile,Mode.grid]
    positivity
  intro i
  have pos : (0:ℝ) < R := by exact_mod_cast w.rpos
  apply (mul_le_mul_iff_right₀ pos).mp
  have s : (w.E i:ℝ) + w.O i ≤ R := by exact_mod_cast w.steps i
  linarith only [(w.even_bounds u i).1,(w.odd_bounds u i).1,s]

def representation (fit : w.Fits u) :
    (w.profile u).Representation R (entries w.U w.C w.E w.O) where
  U := w.U
  p := fun i => w.E i + w.O i
  u := fun i => w.U - w.O i
  C := w.C
  power := w.power
  nondeg := w.good
  coord _ := rfl
  divides := w.divides
  full := by
    have a : (2047:ℝ)*R ≤ 2048*w.power := by exact_mod_cast w.saved
    change (1-1/2048:ℝ)*R ≤ _
    linarith only [a]
  size i := by
    have f : (w.profile u).flags i = if i.val=0 then Mode.c u else 0 := by
      simp only [Grid.flags,profile,Mode.grid,Fin.ext_iff]
    rw [f]
    exact fit.size i
  lowerA i := by
    rw [Nat.cast_add,Nat.cast_sub (w.odds i)]
    linarith only [(w.even_bounds u i).1]
  upperA i := by
    rw [Nat.cast_add,Nat.cast_sub (w.odds i)]
    linarith only [(w.even_bounds u i).2]
  lowerB i := by
    rw [Nat.cast_sub (w.odds i)]
    linarith only [(w.odd_bounds u i).1]
  upperB i := by
    rw [Nat.cast_sub (w.odds i)]
    linarith only [(w.odd_bounds u i).2]

end Packet

end
end ConjectureLab.Collatz.Sparse.HeightGrid
