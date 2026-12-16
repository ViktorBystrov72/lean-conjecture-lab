module

public import ConjectureLab.CollatzExcursionSources
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Counting possible phases by the sum of the rows

The schedule is the floor of an affine function of the position.
At a fixed depth the phase can be discretized without any quantitative
Diophantine statement. The number of allowed increases differs from
the expected value by less than one.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns.Excursion

noncomputable section
open Finset Real Octave

variable {a d : ℝ} {k b i x Y s t : ℕ}

theorem log_two_pos : 0 < log 2 := log_pos (by norm_num)

def line (a : ℝ) (i : ℕ) := ⌊(a+i*log 3)/log 2⌋₊
def stamp (a : ℝ) (b : ℕ) := ∑ i ∈ range (b+1), (line a i - line 0 i)
def cells (k b : ℕ) := (b+1)*(k+1)+1
def rises (b : ℕ) := line 0 b+1-b

def phase (k : ℕ) (a : ℝ) := 0 ≤ a ∧ a < (k+1:ℝ)*log 2

theorem line_box (p : 0 ≤ a) (i : ℕ) :
    (line a i:ℝ)*log 2 ≤ a+i*log 3 ∧ a+i*log 3 < (line a i+1:ℝ)*log 2 := by
  have z : 0 ≤ (a+i*log 3)/log 2 := div_nonneg
    (add_nonneg p (mul_nonneg (Nat.cast_nonneg i) (log_nonneg (by norm_num)))) log_two_pos.le
  exact ⟨(le_div_iff₀ log_two_pos).mp (Nat.floor_le z),
    (div_lt_iff₀ log_two_pos).mp (Nat.lt_floor_add_one _)⟩

theorem line_mono (h : a ≤ d) (i : ℕ) : line a i ≤ line d i :=
  Nat.floor_mono (div_le_div_of_nonneg_right (add_le_add h le_rfl) log_two_pos.le)

theorem line_schedule (p : phase k a) (b : ℕ) : Schedule (line a) k b := by
  constructor
  · have h := (line_box p.1 0).1
    push_cast at h
    by_contra! e
    have l : k+1 ≤ (line a 0:ℝ) := by exact_mod_cast e
    linarith only [p.2,h,mul_le_mul_of_nonneg_right l log_two_pos.le]
  intro i _
  obtain ⟨z,y⟩ := line_box p.1 i
  obtain ⟨u,v⟩ := line_box p.1 (i+1)
  push_cast at u v
  constructor
  · by_contra! e
    have h : (line a (i+1):ℝ) ≤ line a i := by exact_mod_cast (show line a (i+1) ≤ line a i by omega)
    linarith only [z,v,mul_le_mul_of_nonneg_right h log_two_pos.le,log_two_lt_d9,log_three_gt_d9]
  by_contra! e
  have h : (line a i:ℝ)+3 ≤ line a (i+1) := by
    exact_mod_cast (show line a i+3 ≤ line a (i+1) by omega)
  linarith only [y,u,mul_le_mul_of_nonneg_right h log_two_pos.le,log_two_gt_d9,log_three_lt_d9]

theorem add_origin (p : 0 ≤ a) (i : ℕ) : line a i ≤ line a 0 + line 0 i + 1 := by
  have u := (line_box p i).1
  have v := (line_box p 0).2
  have z := (line_box le_rfl i).2
  push_cast at v
  by_contra! e
  have h : (line a 0:ℝ)+line 0 i+2 ≤ line a i := by
    exact_mod_cast (show line a 0+line 0 i+2 ≤ line a i by omega)
  linarith only [u,v,z,mul_le_mul_of_nonneg_right h log_two_pos.le]

theorem permit_sum (p : phase k a) (b : ℕ) : (slice (permit (line a)) 0 b).sum ≤ rises b := by
  have h := (permitted (line_schedule p b) le_rfl).2
  have z := add_origin p.1 b
  unfold rises
  omega

theorem stamp_lt (p : phase k a) (b : ℕ) : stamp a b < cells k b := by
  have h (i : ℕ) (_ : i ∈ range (b+1)) : line a i - line 0 i ≤ k+1 := by
    have z := add_origin p.1 i
    have t := (line_schedule p b).base
    omega
  have l := sum_le_sum h
  rw [sum_const,card_range,smul_eq_mul] at l
  exact Nat.lt_succ_of_le l

private theorem mono_equal (p : 0 ≤ a) (q : a ≤ d) (e : stamp a b = stamp d b)
    (h : i ≤ b) : line a i = line d i := by
  by_contra v
  have l := line_mono q i
  have y := line_mono p i
  have z : stamp a b < stamp d b := by
    apply sum_lt_sum
    · exact fun j _ => Nat.sub_le_sub_right (line_mono q j) _
    exact ⟨i,mem_range.mpr (by omega),by omega⟩
  exact z.ne e

theorem same_line (p : phase k a) (q : phase k d) (e : stamp a b = stamp d b)
    (h : i ≤ b) : line a i = line d i := by
  rcases le_total a d with v|v
  · exact mono_equal p.1 v e h
  exact (mono_equal q.1 v e.symm h).symm

theorem same_sources (p : phase k a) (q : phase k d) (e : stamp a b = stamp d b)
    (h : x ∈ accepted (line a) k b t Y s) : x ∈ accepted (line d) k b t Y s := by
  classical
  obtain ⟨l,T,⟨v,u⟩,w,r⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨l,T,⟨v,fun i hi => by rw [← same_line p q e hi]; exact u i hi⟩,?_,r⟩
  have z : shape (line d) T k b = shape (line a) T k b := by
    apply slice_eq.mpr
    intro j hj
    unfold excess
    rw [same_line p q e (by omega : 1+j ≤ b)]
  rw [z]
  exact w

end
end ConjectureLab.Collatz.Returns.Excursion
