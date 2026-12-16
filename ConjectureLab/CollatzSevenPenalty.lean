module

public import ConjectureLab.CollatzSevenCapacity
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Windows with at most 75 divisions in 47 odd transitions

At exactly 75 divisions only half of the initial weight is needed.
Subtracting the same small threshold before splitting into classes
leaves one error term per starting position.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns.Seven

noncomputable section
open Finset
open scoped Classical
variable {Y T : ℕ → ℕ} {k t N y i : ℕ}

def cell (Y T : ℕ → ℕ) (t i : ℕ) : ℝ :=
  if Good Y T 47 t i then rest 15 (Y i) else 0

def penalty (Y T : ℕ → ℕ) (i : ℕ) : ℝ :=
  cell Y T 70 i + cell Y T 71 i + cell Y T 72 i +
    cell Y T 73 i + cell Y T 74 i + cell Y T 75 i / 2

def quota (t : ℕ) : ℝ := (1 + 15*(H:ℝ)/2^(t+1))*size 47 t

private theorem quota_bound :
    quota 70 + quota 71 + quota 72 + quota 73 + quota 74 + quota 75 / 2 ≤ 400000000 := by
  have a : size 47 70 = 1 := by rw [size,Nat.choose_eq_fast_choose]; decide +kernel
  have b : size 47 71 = 325 := by rw [size,Nat.choose_eq_fast_choose]; decide +kernel
  have c : size 47 72 = 23751 := by rw [size,Nat.choose_eq_fast_choose]; decide +kernel
  have d : size 47 73 = 906192 := by rw [size,Nat.choose_eq_fast_choose]; decide +kernel
  have e : size 47 74 = 23535820 := by rw [size,Nat.choose_eq_fast_choose]; decide +kernel
  have f : size 47 75 = 472733756 := by rw [size,Nat.choose_eq_fast_choose]; decide +kernel
  unfold quota
  rw [a,b,c,d,e,f]
  norm_num [H]

theorem cell_le (r : Run Y T) (S : Finset ℕ) (u : Set.InjOn Y S)
    (l : ∀ i ∈ S, H ≤ Y i) (t : ℕ) : ∑ i ∈ S, cell Y T t i ≤ quota t := by
  let R := S.filter (Good Y T 47 t)
  have q := full_capacity (k:=47) (t:=t) r R (u.mono (filter_subset _ _))
    (fun _ h => (mem_filter.mp h).2) (fun i h => l _ (mem_filter.mp h).1) 15
  unfold cell quota
  rw [← sum_filter]
  simpa only [Nat.cast_ofNat] using q

theorem penalty_sum (r : Run Y T) (S : Finset ℕ) (u : Set.InjOn Y S)
    (l : ∀ i ∈ S, H ≤ Y i) : ∑ i ∈ S, penalty Y T i ≤ 400000000 := by
  have f := cell_le r S u l
  unfold penalty
  simp only [sum_add_distrib,← sum_div]
  linarith only [f 70,f 71,f 72,f 73,f 74,f 75,quota_bound]

theorem penalty_nonneg (Y T : ℕ → ℕ) (i : ℕ) : 0 ≤ penalty Y T i := by
  have p (t : ℕ) : 0 ≤ cell Y T t i := by
    rw [cell]; split
    · exact le_max_left _ _
    exact le_rfl
  unfold penalty
  linarith only [p 70,p 71,p 72,p 73,p 74,p 75]

private theorem cell_here (h : Good Y T 47 t i) :
    mass (Y i) ≤ cell Y T t i + 1/2^15 := by
  rw [cell,ite_eq_left h,rest]
  exact sub_le_iff_le_add.mp (le_max_right _ _)

private theorem step_ratio {y z a : ℕ} (p : H ≤ y) (l : H ≤ z)
    (e : 125*z ≤ a*y) : mass y ≤ (a:ℝ)/125 * mass z := by
  have u : (0:ℝ) < y := Nat.cast_pos.mpr ((by decide : 0 < H).trans_le p)
  have v : (0:ℝ) < z := Nat.cast_pos.mpr ((by decide : 0 < H).trans_le l)
  have g : 125*(z:ℝ) ≤ a*(y:ℝ) := by exact_mod_cast e
  unfold mass
  field_simp
  linarith only [mul_le_mul_of_nonneg_left g (Nat.cast_nonneg (α:=ℝ) H),g]

private theorem advance (r : Run Y T) (l : ∀ j ≤ i+47, H ≤ Y j) :
    (75 ≤ T (i+47)-T i → mass (Y i) ≤ 88/125 * mass (Y (i+47))) ∧
    (76 ≤ T (i+47)-T i → mass (Y i) ≤ 44/125 * mass (Y (i+47))) := by
  have a := ((r.shift i).window (n:=47) (by decide) (fun j h => l _ (by omega))).2
  simp only [Nat.add_zero] at a
  have w (s : ℕ) (p : s ≤ T (i+47)-T i) :
      10^15*2^s*Y (i+47) ≤ (10^15+47)*3^47*Y i := by
    exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide : 0 < 2) p))) a
  constructor
  · intro h
    have v := w 75 h
    have q := step_ratio (a:=88) (l i (by omega)) (l (i+47) le_rfl)
      (by norm_num at v; omega)
    exact_mod_cast q
  intro h
  have v := w 76 h
  have q := step_ratio (a:=44) (l i (by omega)) (l (i+47) le_rfl)
    (by norm_num at v; omega)
  exact_mod_cast q

theorem safe_step (r : Run Y T) (l : ∀ j ≤ i+47, H ≤ Y j)
    (h : Safe (fun j => Y (i+j)) 47) :
    mass (Y i) ≤ 44/125 * mass (Y (i+47)) + 1/2^15 + penalty Y T i := by
  have p (t : ℕ) : 0 ≤ cell Y T t i := by
    rw [cell]; split
    · exact le_max_left _ _
    exact le_rfl
  obtain ⟨a,b⟩ := advance r l
  by_cases z : 76 ≤ T (i+47)-T i
  · linarith only [b z,penalty_nonneg Y T i]
  unfold penalty
  have g := slot_minimum (r.shift i) h rfl
  have m (t : ℕ) (e : T (i+47)-T i=t) := cell_here (Y:=Y) (T:=T) (t:=t) (i:=i) ⟨h,e⟩
  have f := mass_nonneg (Y (i+47))
  rcases (show T (i+47)-T i=70 ∨ T (i+47)-T i=71 ∨ T (i+47)-T i=72 ∨
      T (i+47)-T i=73 ∨ T (i+47)-T i=74 ∨ T (i+47)-T i=75 by omega)
      with e|e|e|e|e|e
  · linarith only [m 70 e,p 71,p 72,p 73,p 74,p 75,f]
  · linarith only [m 71 e,p 70,p 72,p 73,p 74,p 75,f]
  · linarith only [m 72 e,p 70,p 71,p 73,p 74,p 75,f]
  · linarith only [m 73 e,p 70,p 71,p 72,p 74,p 75,f]
  · linarith only [m 74 e,p 70,p 71,p 72,p 73,p 75,f]
  linarith only [m 75 e,p 70,p 71,p 72,p 73,p 74,a e.ge]

end
end ConjectureLab.Collatz.Returns.Seven
