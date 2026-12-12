module

public import ConjectureLab.CollatzLaps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Windows of good separation for irrational rotations

Take a record denominator. Its determinant with any shorter rational
approximation has absolute value at least one. The resulting window
bound is uniform in its starting point.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Periods
open Finset

def Nonresonant (α : ℝ) : Prop :=
  0 < α ∧ ∀ d : ℕ, 0 < d → ∀ b : ℕ, d * α ≠ b

/-- The width is Q. Distances at nonzero differences strictly below
that width pay at least one unit after scaling by 2Q. -/
def Window (α : ℝ) (Q : ℕ) : Prop :=
  0 < Q ∧ ∀ d : ℕ, 0 < d → d < Q → ∀ b : ℕ, 1 ≤ 2*Q*|d*α-b|

private theorem close_multiple {α ε : ℝ} (ha : 0 < α) (he : 0 < ε) :
    ∃ d : ℕ, 0 < d ∧ ∃ b : ℕ, |d*α-b| < ε := by
  obtain ⟨B, big⟩ := exists_nat_gt (1/ε)
  have bp : (0 : ℝ) < B := lt_trans (by positivity) big
  let f := fun i : ℕ => i*α
  let r := fun i => f i - ⌊f i⌋₊
  let box := fun i => ⌊B * r i⌋₊
  have bound (i : ℕ) : 0 ≤ r i ∧ r i < 1 := by
    have p : 0 ≤ f i := by unfold f; positivity
    unfold r
    exact ⟨sub_nonneg.mpr (Nat.floor_le p), by linarith [Nat.lt_floor_add_one (f i)]⟩
  have inside : Set.MapsTo box (range (B+1)) (range B) := by
    intro i _
    apply mem_range.mpr
    apply (Nat.floor_lt (mul_nonneg bp.le (bound i).1)).mpr
    exact mul_lt_of_lt_one_right bp (bound i).2
  obtain ⟨i, j, lt, eq⟩ : ∃ i j, i < j ∧ box i = box j := by
    obtain ⟨i, _, j, _, ne, eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
      (by simp : (range B).card < (range (B+1)).card) inside
    rcases lt_or_gt_of_ne ne with l | g
    · exact ⟨i, j, l, eq⟩
    · exact ⟨j, i, g, eq.symm⟩
  have le : ⌊f i⌋₊ ≤ ⌊f j⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right (by exact_mod_cast lt.le) ha.le)
  refine ⟨j-i, by omega, ⌊f j⌋₊ - ⌊f i⌋₊, ?_⟩
  have low (x : ℕ) : (box x : ℝ) ≤ B * r x := Nat.floor_le (mul_nonneg bp.le (bound x).1)
  have hi (x : ℕ) : B * r x < box x + (1 : ℝ) := Nat.lt_floor_add_one _
  rw [Nat.cast_sub lt.le, Nat.cast_sub le, show ((j : ℝ)-i)*α-((⌊f j⌋₊ : ℝ)-⌊f i⌋₊) =
    r j - r i by unfold r f; ring]
  have big' := (div_lt_iff₀ he).mp big
  apply lt_of_mul_lt_mul_left _ bp.le
  rw [← abs_of_pos bp, ← abs_mul, abs_of_pos bp, abs_lt]
  have a := low i
  have b := hi i
  rw [eq] at a b
  constructor <;> linarith only [a, b, low j, hi j, big']

theorem Nonresonant.margin {α : ℝ} (h : Nonresonant α) (N : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d : ℕ, 0 < d → d ≤ N → ∀ b : ℕ, ε ≤ |d*α-b| := by
  induction N with
  | zero => exact ⟨1, one_pos, fun d hd le => by omega⟩
  | succ N ih =>
    obtain ⟨ε, pos, avoid⟩ := ih
    let x := ((N+1 : ℕ) : ℝ)*α
    let l := ⌊x⌋₊
    have xp : 0 ≤ x := mul_nonneg (by positivity) h.1.le
    have left : (l : ℝ) < x :=
      lt_of_le_of_ne (Nat.floor_le xp) (h.2 _ (Nat.succ_pos N) _).symm
    have right : x < (l : ℝ)+1 := Nat.lt_floor_add_one _
    refine ⟨min ε (min (x-l) (l+1-x)), lt_min pos
      (lt_min (sub_pos.mpr left) (sub_pos.mpr right)), fun d hd le b => ?_⟩
    rcases Nat.lt_or_eq_of_le le with small | rfl
    · exact (min_le_left _ _).trans (avoid d hd (by omega) b)
    apply min_le_of_right_le
    by_cases hb : b ≤ l
    · exact min_le_of_left_le ((sub_le_sub_left (by exact_mod_cast hb) x).trans (le_abs_self _))
    · have hi : (l : ℝ)+1 ≤ b := by exact_mod_cast show l+1 ≤ b by omega
      rw [abs_sub_comm]
      exact min_le_of_right_le ((sub_le_sub_right hi x).trans (le_abs_self _))


private theorem determinant {α : ℝ} {Q B d b : ℕ} (pos : 0 < d) (lt : d < Q)
    (best : |Q*α-B| < |d*α-b|) : 1 ≤ 2*Q*|d*α-b| := by
  have d0 : (0 : ℝ) < d := by exact_mod_cast pos
  have dq : (d : ℝ) < Q := by exact_mod_cast lt
  have small : (d : ℝ)*|Q*α-B| < Q*|d*α-b| := by
    exact (mul_lt_mul_of_pos_left best d0).trans_le
      (mul_le_mul_of_nonneg_right dq.le (abs_nonneg _))
  have ne : (Q : ℤ)*b ≠ (d : ℤ)*B := by
    intro eq
    have e : (Q : ℝ)*b = (d : ℝ)*B := by exact_mod_cast eq
    have same : (d : ℝ)*(Q*α-B) = (Q : ℝ)*(d*α-b) := by linarith only [e]
    have h := congrArg (fun x : ℝ => |x|) same
    rw [abs_mul, abs_mul, abs_of_pos d0, abs_of_pos (d0.trans dq)] at h
    exact small.ne h
  have det : (1 : ℝ) ≤ |(Q : ℝ)*b-(d : ℝ)*B| := by
    have one : (1 : ℤ) ≤ |(Q : ℤ)*b-(d : ℤ)*B| :=
      Int.add_one_le_of_lt (abs_pos.mpr (sub_ne_zero.mpr ne))
    exact_mod_cast one
  rw [show (Q : ℝ)*b-(d : ℝ)*B = (d : ℝ)*(Q*α-B) - (Q : ℝ)*(d*α-b) by ring] at det
  have bound := det.trans (abs_sub _ _)
  rw [abs_mul, abs_mul, abs_of_pos d0, abs_of_pos (d0.trans dq)] at bound
  linarith only [bound, small]

theorem Nonresonant.windows {α : ℝ} (h : Nonresonant α) (N : ℕ) :
    ∃ Q > N, Window α Q := by
  classical
  obtain ⟨ε, pos, avoid⟩ := h.margin N
  have ex := close_multiple h.1 pos
  let Q := Nat.find ex
  obtain ⟨qp, B, near⟩ := Nat.find_spec ex
  have high : N < Q := lt_of_not_ge fun le => (not_lt_of_ge (avoid Q qp le B)) near
  refine ⟨Q, high, qp, fun d hd lt b => determinant (B := B) hd lt (near.trans_le ?_)⟩
  exact le_of_not_gt fun bad => not_lt_of_ge (Nat.find_min' ex ⟨hd, b, bad⟩) lt

/-- Two distinct integer coordinates in a window cannot both yield the
same small signed error to within 1/(2Q). -/
theorem Window.separates {α : ℝ} {Q i j : ℕ} (w : Window α Q) (ha : 0 < α)
    (lt : i < j) (near : j < i+Q) (u v : ℕ) :
    1 ≤ 2*Q*|((j : ℝ)*α-v) - ((i : ℝ)*α-u)| := by
  have b := w.2 (j-i) (by omega) (by omega) (v-u)
  rw [Nat.cast_sub lt.le] at b
  apply b.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  by_cases hv : u ≤ v
  · rw [Nat.cast_sub hv, show ((j : ℝ)-i)*α-((v : ℝ)-u) =
      ((j : ℝ)*α-v) - ((i : ℝ)*α-u) by ring]
  · rw [show v-u = 0 by omega, Nat.cast_zero, sub_zero,
      abs_of_nonneg (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast lt.le)) ha.le)]
    apply le_trans _ (le_abs_self _)
    have le : (v : ℝ) ≤ u := by exact_mod_cast show v ≤ u by omega
    linarith only [le]

end Periods
end ConjectureLab.Collatz
