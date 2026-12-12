module

public import ConjectureLab.CollatzChoiceRoutes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log

/-!
# Leading digits under division by powers of two and three

For every prescribed positive head m, all large enough integers have
a quotient m by some 2^i 3^j. The proof uses only integer inequalities.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Choices
open Finset

def Smooth (x : ℕ) : Prop := ∃ i j : ℕ, x = 2 ^ i * 3 ^ j

theorem Smooth.pos {x : ℕ} (h : Smooth x) : 0 < x := by
  obtain ⟨i, j, rfl⟩ := h
  positivity

theorem Smooth.mul {x y : ℕ} (hx : Smooth x) (hy : Smooth y) : Smooth (x*y) := by
  obtain ⟨i, j, rfl⟩ := hx
  obtain ⟨k, l, rfl⟩ := hy
  exact ⟨i+k, j+l, by rw [pow_add, pow_add]; ring⟩

theorem Smooth.pow {x : ℕ} (hx : Smooth x) (t : ℕ) : Smooth (x ^ t) := by
  obtain ⟨i, j, rfl⟩ := hx
  exact ⟨i*t, j*t, by rw [mul_pow, pow_mul, pow_mul]⟩

private theorem unequal {i j : ℕ} (lt : i < j) (u v : ℕ) :
    2 ^ u * 3 ^ i ≠ 2 ^ v * 3 ^ j := by
  intro eq
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt lt
  rw [hd, pow_succ, pow_add, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_right_comm
    (2 ^ v) (3 ^ i), Nat.mul_right_comm _ (3 ^ i)] at eq
  have e := Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 3 ^ i) eq
  have div : 3 ∣ 2 ^ u := by rw [e]; exact dvd_mul_left _ _
  exact (show ¬ 3 ∣ 2 by decide) ((show Nat.Prime 3 by decide).dvd_of_dvd_pow div)

/-- Pigeonhole the normalized powers of three in one binary octave. -/
theorem close_scales (m : ℕ) (pos : 0 < m) :
    ∃ A B : ℕ, Smooth A ∧ Smooth B ∧ B < A ∧ m*A < (m+1)*B := by
  let d := fun i => 2 ^ Nat.log 2 (3 ^ i)
  let f := fun i => m * 3 ^ i / d i
  have dp (i : ℕ) : 0 < d i := by unfold d; positivity
  have lo (i : ℕ) : m ≤ f i := by
    apply (Nat.le_div_iff_mul_le (dp i)).mpr
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (by positivity))
  have hi (i : ℕ) : f i < 2*m := by
    apply (Nat.div_lt_iff_lt_mul (dp i)).mpr
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (3 ^ i)
    rw [pow_succ'] at h
    rw [Nat.mul_comm 2 m, Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left h pos
  have same : ∃ i j, i < j ∧ f i = f j := by
    have maps : Set.MapsTo (fun i => f i - m) (range (m+1)) (range m) :=
      fun i _ => mem_range.mpr (by change f i - m < m; have := hi i; omega)
    obtain ⟨i, _, j, _, ne, eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
      (by simp : (range m).card < (range (m+1)).card) maps
    have e : f i = f j := by have := lo i; have := lo j; omega
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact ⟨i, j, lt, e⟩
    · exact ⟨j, i, gt, e.symm⟩
  have near (i j : ℕ) (eq : f i = f j) :
      m*(d j * 3 ^ i) < (m+1)*(d i * 3 ^ j) := by
    have h : m * 3 ^ i < (f i+1) * d i :=
      (Nat.div_lt_iff_lt_mul (dp i)).mp (Nat.lt_succ_self _)
    have l : f j * d j ≤ m * 3 ^ j := Nat.div_mul_le_self _ _
    have k : d j ≤ 3 ^ j := Nat.pow_log_le_self 2 (by positivity)
    rw [eq] at h
    calc
      _ = (m * 3 ^ i) * d j := by ring
      _ < ((f j+1)*d i)*d j := Nat.mul_lt_mul_of_pos_right h (dp j)
      _ = (f j * d j + d j) * d i := by ring
      _ ≤ (m * 3 ^ j + 3 ^ j) * d i := Nat.mul_le_mul_right _ (Nat.add_le_add l k)
      _ = _ := by ring
  obtain ⟨i, j, lt, eq⟩ := same
  have s (u v : ℕ) : Smooth (d u * 3 ^ v) := ⟨_, _, rfl⟩
  rcases lt_or_gt_of_ne (unequal lt (Nat.log 2 (3 ^ j)) (Nat.log 2 (3 ^ i))) with h | h
  · exact ⟨_, _, s i j, s j i, h, near j i eq.symm⟩
  · exact ⟨_, _, s j i, s i j, h, near i j eq⟩


private theorem scale_growth {A B : ℕ} (gap : B < A) (i : ℕ) :
    (B+i)*B^i ≤ B*A^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, pow_succ]
    calc
      _ ≤ ((B+i)*B^i) * (B+1) := by
        have := Nat.zero_le (i*B^i)
        linarith only [this]
      _ ≤ (B*A^i)*A := Nat.mul_le_mul ih gap
      _ = _ := by rw [mul_assoc]

/-- For every positive integer m, all sufficiently large inputs have
an initial block equal to m after deleting some low binary and ternary digits. -/
theorem smooth_prefix_bounded (m : ℕ) (pos : 0 < m) :
    ∃ N K : ℕ, ∀ x ≥ N, ∃ i j : ℕ, j ≤ K ∧ x / (2 ^ i * 3 ^ j) = m := by
  obtain ⟨A, B, ha, hb, lt, near⟩ := close_scales m pos
  have bp := hb.pos
  have span : 2 * B ^ B ≤ A ^ B := by
    apply Nat.le_of_mul_le_mul_left _ bp
    rw [← mul_assoc, mul_two]
    exact scale_growth lt B
  let g := m * B ^ B
  have gp : 0 < g := by unfold g; positivity
  obtain ⟨a, b, ea⟩ := ha
  obtain ⟨c, d, eb⟩ := hb
  refine ⟨g, (b+d)*B, fun x big => ?_⟩
  let r := Nat.log 2 (x/g)
  have low : 2 ^ r * g ≤ x :=
    (Nat.le_div_iff_mul_le gp).mp
      (Nat.pow_log_le_self 2 (Nat.ne_of_gt ((Nat.le_div_iff_mul_le gp).mpr (by simpa))))
  have high : x < 2 ^ (r+1) * g :=
    (Nat.div_lt_iff_lt_mul gp).mp (Nat.lt_pow_succ_log_self (by decide) _)
  let f := fun i : ℕ => 2 ^ r * (A ^ i * B ^ (B-i))
  have left : m*f 0 ≤ x := by simpa [f, g, mul_left_comm, mul_comm, mul_assoc] using low
  have right : x < m*f B := by
    simp only [f, Nat.sub_self, pow_zero, mul_one]
    apply high.trans_le
    rw [pow_succ, show g = m * B ^ B by rfl]
    calc
      _ = m * (2 ^ r * (2 * B ^ B)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ span)
  have between : ∃ i < B, m*f i ≤ x ∧ x < m*f (i+1) := by
    have some : ∃ j, x < m*f j := ⟨B, right⟩
    have first := Nat.find_spec some
    have le := Nat.find_min' some right
    cases e : Nat.find some with
    | zero => rw [e] at first; omega
    | succ i =>
      rw [e] at first le
      exact ⟨i, by omega, Nat.le_of_not_lt (Nat.find_min some (by omega)), first⟩
  obtain ⟨i, hi, le, gt⟩ := between
  have fp : 0 < f i := by
    have ap := bp.trans lt
    dsimp only [f]
    positivity
  have up : m*f (i+1) ≤ (m+1)*f i := by
    dsimp only [f]
    rw [show B-i = B-(i+1)+1 by omega, pow_succ B, pow_succ A]
    have h := Nat.mul_le_mul_right (2 ^ r * A ^ i * B ^ (B-(i+1))) near.le
    convert h using 1 <;> ring
  have eq : x / f i = m := le_antisymm
    (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul fp).mpr (gt.trans_le up)))
    ((Nat.le_div_iff_mul_le fp).mpr le)
  refine ⟨r + (a*i+c*(B-i)), b*i+d*(B-i), ?_, ?_⟩
  · rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hi.le) (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have form : f i = 2 ^ (r + (a*i+c*(B-i))) * 3 ^ (b*i+d*(B-i)) := by
    dsimp only [f]
    rw [ea, eb, mul_pow, mul_pow, pow_add, pow_add, pow_add]
    simp only [pow_mul]
    ring
  rwa [← form]

theorem smooth_prefix (m : ℕ) (pos : 0 < m) :
    ∃ N : ℕ, ∀ x ≥ N, ∃ i j : ℕ, x / (2 ^ i * 3 ^ j) = m := by
  obtain ⟨N, _, h⟩ := smooth_prefix_bounded m pos
  refine ⟨N, fun x big => ?_⟩
  obtain ⟨i, j, _, eq⟩ := h x big
  exact ⟨i, j, eq⟩

end Choices
end ConjectureLab.Collatz
