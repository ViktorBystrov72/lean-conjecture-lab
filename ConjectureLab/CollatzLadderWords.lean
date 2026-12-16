module

public import ConjectureLab.CollatzLadderFloor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Turning a failed height-one word into a large input

The prefix-sum test uses the fixed slope 1054/665. A failing word
supplies two positions. At depth at most 74, the oriented displacement
between those positions is either 53, minus 41, or has grid excess
at least 13. No assumption on the global width of the cycle is made.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns.Ladder

open Finset Real

variable {Y T : ℕ → ℕ} {m y b i j a c w : ℕ}

def compatible (b : ℕ) (T : ℕ → ℕ) : Prop :=
  ∀ i ≤ b, ∀ j ≤ b, 1054*i + 665*T j < 1054*j + 665*T i + 1330

/-- The finite count required from the independent source computation. -/
noncomputable def sources (b w : ℕ) : Finset ℕ := by
  classical
  exact (range (w+1)).filter fun y => ∃ Z U, Run Z U ∧ Z 0 = y ∧ compatible b U

theorem mem_sources (r : Run Y T) (p : Y 0 ≤ w) (c : compatible b T) :
    Y 0 ∈ sources b w := by
  classical
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),Y,T,r,rfl,c⟩

theorem sources_mono (q : a ≤ b) (p : w ≤ c) : sources b w ⊆ sources a c := by
  classical
  intro x h
  obtain ⟨h₀,Z,U,r,f,v⟩ := mem_filter.mp h
  have := mem_range.mp h₀
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),Z,U,r,f,
    fun _ hi _ hj => v _ (hi.trans q) _ (hj.trans q)⟩

def surplus (T : ℕ → ℕ) (i j : ℕ) : ℤ :=
  1054*((i:ℤ)-j)-665*((T i:ℤ)-T j+2)

/-- The basis vectors in (displacement, excess) coordinates are
(12,13) and (-41,11). -/
theorem small_excess (u : i ≤ 74) (v : j ≤ 74) (p : 0 ≤ surplus T i j) :
    13 ≤ surplus T i j ∨
    (i+41 = j ∧ surplus T i j = 11) ∨
    (i = j+53 ∧ surplus T i j = 2) := by
  let h := (i:ℤ)-j
  let k := (T i:ℤ)-T j+2
  let d := 65*h - 41*k
  let e := 19*h - 12*k
  have l : h = 12*d-41*e := by unfold d e; omega
  have t : surplus T i j = 13*d+11*e := by unfold d e h k surplus; omega
  have w : -74 ≤ h ∧ h ≤ 74 := by unfold h; omega
  have z : 11*h+41*surplus T i j = 665*d := by omega
  by_cases b : 13 ≤ surplus T i j
  · exact Or.inl b
  have a : d = -1 ∨ d = 0 ∨ d = 1 := by omega
  have f : h ≠ 0 := by
    intro q
    have ij : i = j := by unfold h at q; omega
    rw [ij] at p
    unfold surplus at p
    omega
  have g : h = (i:ℤ)-j := rfl
  rcases a with a|a|a <;> omega

theorem witness (u : b ≤ 74) (f : ¬ compatible b T) :
    ∃ i ≤ b, ∃ j ≤ b, 2 ≤ surplus T i j ∧
       (i < 53 → 11 ≤ surplus T i j) ∧
       (i < 53 → b < i+41 → 13 ≤ surplus T i j) := by
  unfold compatible at f
  push Not at f
  obtain ⟨i,v,j,w,p⟩ := f
  have a : 0 ≤ surplus T i j := by unfold surplus; omega
  have z := small_excess (v.trans u) (w.trans u) a
  exact ⟨i,v,j,w,by omega,by omega,by omega⟩

/-- Translate the lattice excess into a multiplicative threshold.
The last hypothesis is a rational comparison, independent of the run. -/
theorem height (r : Run Y T) (h : ∀ k, m ≤ orbit step k (Y 0))
    (p : 2^71 ≤ m) (u : i < 665) (v : j < 665)
    {t : ℕ} (g : (t:ℤ) ≤ surplus T i j)
    (q : 0 < c) (k : (a:ℝ) ≤ 4*c*(1 + t*0.00104232 - 1/10000)) :
    a*m < c*Y i := by
  have loc (l : ℕ) (b : l < 665) :
      log (Y 0) + (1054*(l:ℝ)-665*T l)*pitch ≤ log (Y l) ∧
      log (Y l) ≤ log (Y 0) + (1054*(l:ℝ)-665*T l)*pitch + 1/10000 := by
    have h₀ : High (2^71) (Y 0) (T l+l) := fun d _ => p.trans (h d)
    simpa only [(r.follow l).1] using h₀.index_bound (r.follow l).2 b
  have x : m ≤ Y j := by rw [← (r.follow j).1]; exact h _
  have x₀ : 0 < Y j := by omega
  have y₀ : 0 < Y i := by have := r.odd i; omega
  have g' : (t:ℝ) ≤ 1054*((i:ℝ)-j)-665*((T i:ℝ)-T j+2) := by
    unfold surplus at g
    exact_mod_cast g
  have d : (t:ℝ)*0.00104232 ≤
      (1054*((i:ℝ)-j)-665*((T i:ℝ)-T j+2))*pitch :=
    (mul_le_mul_of_nonneg_left pitch_bounds.1 (Nat.cast_nonneg t)).trans
      (mul_le_mul_of_nonneg_right g' (by linarith only [pitch_bounds.1]))
  let z := (t:ℝ)*0.00104232 - 1/10000
  have l : z + (log 2 + log 2 + log (Y j)) ≤ log (Y i) := by
    have g₁ := (loc i u).1
    have g₂ := (loc j v).2
    unfold pitch at *
    unfold z
    linarith only [d,g₁,g₂]
  have e := exp_le_exp.mpr l
  rw [exp_add,exp_add,exp_add,exp_log (by norm_num),exp_log (by positivity),
      exp_log (by positivity)] at e
  have ne : z ≠ 0 := by
    by_cases tz : t = 0
    · norm_num [z,tz]
    have t₁ : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
    unfold z
    linarith only [t₁]
  have t' := add_one_lt_exp ne
  have y : (a:ℝ) < 4*c*exp z := by
    have a₀ : (a:ℝ) ≤ 4*c*(z+1) := by unfold z; linarith only [k]
    exact a₀.trans_lt (mul_lt_mul_of_pos_left t' (by positivity))
  have z₁ := mul_lt_mul_of_pos_right y (by positivity : (0:ℝ) < Y j)
  have z₂ := mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) c)
  have z₃ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr x) (Nat.cast_nonneg (α:=ℝ) a)
  have fin : (a:ℝ)*m < c*Y i := by linarith only [z₁,z₂,z₃]
  exact_mod_cast fin

end ConjectureLab.Collatz.Returns.Ladder
