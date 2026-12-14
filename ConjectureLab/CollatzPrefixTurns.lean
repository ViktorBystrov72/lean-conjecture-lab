module

public import ConjectureLab.CollatzPrefixCycles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The change of relative ternary scale

On two distinct periodic vertices the relative scale is the integer
floor of log base three of the ratio. Its change under one simultaneous
step is the difference of the parities, corrected by two directed marks.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Prefixes
open Finset

open Periods
variable {x y a b : ℕ}

/-- The integer part of log₃(y/x) on distinct positive ternary units. -/
def scale (x y : ℕ) : ℤ :=
  if x < y then (Nat.log 3 (y/x) : ℤ) else -(Nat.log 3 (x/y) : ℤ)-1

structure Separate (x y : ℕ) : Prop where
  left : 0 < x
  right : 0 < y
  lunit : ¬3 ∣ x
  runit : ¬3 ∣ y
  diff : x ≠ y

theorem Separate.symm (h : Separate x y) : Separate y x :=
  ⟨h.right,h.left,h.runit,h.lunit,h.diff.symm⟩

theorem Separate.reverse (h : Separate x y) : scale y x = -scale x y-1 := by
  have := h.diff
  rw [scale, scale]
  split <;> split <;> omega

private theorem Separate.nat (h : Separate x y) (k : ℕ) :
    (k : ℤ) ≤ scale x y ↔ 3^k*x < y := by
  have ne : 3^k*x ≠ y := by simpa using scaled_ne (a := k) (b := 0) h.lunit h.runit h.diff
  rw [scale]
  split
  · next lt =>
    rw [Int.ofNat_le, Nat.le_log_iff_pow_le (by decide) (Nat.div_pos lt.le h.left).ne',
      Nat.le_div_iff_mul_le h.left]
    exact ⟨fun le => lt_of_le_of_ne le ne, fun lt => lt.le⟩
  have : x ≤ 3^k*x := Nat.le_mul_of_pos_left _ (by positivity)
  omega

theorem Separate.cut (h : Separate x y) (a b : ℕ) :
    (a : ℤ) - b ≤ scale x y ↔ 3^a*x < 3^b*y := by
  rcases le_total b a with le | le
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [pow_add, mul_assoc, mul_lt_mul_iff_right₀ (by positivity : (0:ℕ) < 3^b), ← h.nat]
    omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  have ne : 3^k*y ≠ x := by simpa using scaled_ne (a := k) (b := 0) h.runit h.lunit h.diff.symm
  rw [pow_add, mul_assoc, mul_lt_mul_iff_right₀ (by positivity : (0:ℕ) < 3^a)]
  have known := h.symm.nat k
  rw [h.reverse] at known
  omega

/-- Take out the shift caused by unequal odd-step counts. -/
def moved (x y : ℕ) : ℤ :=
  scale (shortcut x) (shortcut y) + (x % 2 : ℕ) - (y % 2 : ℕ)

private theorem step (x : ℕ) : 6*shortcut x = 3^(x%2)*(3*x+x%2) := by
  rw [shortcut]
  rcases Nat.mod_two_eq_zero_or_one x with e | e <;> rw [e] <;> norm_num <;> omega

private theorem moved_cut (h : Separate (shortcut x) (shortcut y)) (a b : ℕ) :
    (a : ℤ) - b ≤ moved x y ↔
      3^a * (3*x+x%2) < 3^b * (3*y+y%2) := by
  have c := h.cut (a+y%2) (b+x%2)
  rw [pow_add, pow_add] at c
  have eq : 3^a*3^(y%2)*shortcut x < 3^b*3^(x%2)*shortcut y ↔
      3^a * (3*x+x%2) < 3^b * (3*y+y%2) := by
    rw [← mul_lt_mul_iff_right₀ (by decide : (0:ℕ) < 6),
      show 6*(3^a*3^(y%2)*shortcut x) = 3^a*3^(y%2)*(6*shortcut x) by ring,
      show 6*(3^b*3^(x%2)*shortcut y) = 3^b*3^(x%2)*(6*shortcut y) by ring,
      step, step]
    rw [show 3^a*3^(y%2)*(3^(x%2)*(3*x+x%2)) =
        (3^(x%2)*3^(y%2))*(3^a*(3*x+x%2)) by ring,
        show 3^b*3^(x%2)*(3^(y%2)*(3*y+y%2)) =
        (3^(x%2)*3^(y%2))*(3^b*(3*y+y%2)) by ring,
        mul_lt_mul_iff_right₀ (by positivity : (0:ℕ) < 3^(x%2)*3^(y%2))]
  rw [← eq, ← c]
  unfold moved
  omega


private theorem reverse_move (h : Separate (shortcut x) (shortcut y)) :
    moved y x = -moved x y-1 := by
  rw [moved, moved, h.reverse]
  omega

/-- At most one ternary boundary can pass between the two points. -/
private theorem drop_at (h : Separate x y) (k : Separate (shortcut x) (shortcut y))
    {z : ℤ} (lo : moved x y < z) (up : z ≤ scale x y) :
    z = scale x y ∧ Mark x y := by
  obtain ⟨a,b,eq⟩ : ∃ a b : ℕ, z = (a : ℤ)-b := ⟨z.toNat,(-z).toNat,by omega⟩
  have l : 3^a*x < 3^b*y := (h.cut a b).mp (by omega)
  have rev := reverse_move k
  have r : 3^b*(3*y+y%2) < 3^a*(3*x+x%2) := (moved_cut k.symm b a).mp (by omega)
  have high : 3*(3^b*y) < 3^a*(3*x+x%2) := by
    rw [Nat.mul_left_comm]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) r
  have odd : x % 2 = 1 := by
    by_contra! ev
    rw [show x%2 = 0 by omega, Nat.add_zero, Nat.mul_left_comm (3^a)] at high
    omega
  rw [odd] at high
  obtain ⟨e, large, count, left, right⟩ := ternary_gap l high
  refine ⟨?_, odd, e, large, left, right⟩
  have cap : y < 3^(e+1)*x := by
    rw [pow_succ, mul_assoc]
    have := Nat.mul_le_mul_left (3^e) (show 3*x+1 ≤ 3*(3*x) by omega)
    rw [Nat.mul_left_comm (3^e) 3 (3*x)] at this
    omega
  have other := h.nat (e+1)
  omega

private theorem drop_mark (h : Separate x y) (k : Separate (shortcut x) (shortcut y))
    (mark : Mark x y) : moved x y < scale x y := by
  obtain ⟨odd, r, _, left, right⟩ := mark
  have le : (r : ℤ) ≤ scale x y := (h.nat r).mpr left
  by_contra! big
  have c := (moved_cut k r 0).mp (by omega)
  rw [odd, pow_zero, one_mul] at c
  omega

/-- One if x is odd and the ternary digits of y begin with those of x
followed by zero. If three does not divide y, another digit must follow. -/
def flag (x y : ℕ) : ℕ :=
  if x%2 = 0 then 0 else hits 3 y (3*x)

theorem flag_iff (unit : ¬3 ∣ y) : flag x y = 1 ↔ Mark x y := by
  rcases Nat.mod_two_eq_zero_or_one x with ev | odd
  · simp [flag, Mark, ev]
  rw [flag, ite_eq_right (by omega : ¬x%2 = 0)]
  exact ternary_iff odd unit

theorem flag_le (x y : ℕ) : flag x y ≤ 1 := by
  rw [flag]
  split
  · exact Nat.zero_le _
  exact hits_le _ _ _

private theorem drop_count (h : Separate x y) (k : Separate (shortcut x) (shortcut y)) :
    (moved x y < scale x y ∧ flag x y = 1 ∧ moved x y+1 = scale x y) ∨
    (scale x y ≤ moved x y ∧ flag x y = 0) := by
  rcases lt_or_ge (moved x y) (scale x y) with less | le
  · obtain ⟨e,mark⟩ := drop_at h k (z := moved x y+1) (by omega) (by omega)
    exact .inl ⟨less,(flag_iff h.runit).mpr mark,e⟩
  have ne : flag x y ≠ 1 := fun eq => le.not_gt (drop_mark h k ((flag_iff h.runit).mp eq))
  have := flag_le x y
  exact .inr ⟨le,by omega⟩

theorem scale_change (h : Separate x y) (k : Separate (shortcut x) (shortcut y)) :
    scale (shortcut x) (shortcut y) + (x%2 : ℕ) + (flag x y : ℤ) =
    scale x y + (y%2 : ℕ) + (flag y x : ℤ) := by
  have a := drop_count h k
  have b := drop_count h.symm k.symm
  rw [h.reverse, reverse_move k] at b
  unfold moved at a b
  omega


variable {n p z q : ℕ}

theorem permute {M : Type*} [AddCommMonoid M] (h : Lap n p) (f : ℕ → M) :
    ∑ i ∈ vertices n p, f (shortcut i) = ∑ i ∈ vertices n p, f i := by
  have fixed := (identical_iff (fun _ hx => h.vertex_pos hx)).mp (lap h)
  rw [← sum_image (card_image_iff.mp (congrArg card fixed)), fixed]

theorem vertex_count (h : Lap n p) : (vertices n p).card = p := by
  rw [vertices, card_image_iff.mpr h.simple, card_range]

private theorem parity_sum (n p : ℕ) :
    ∑ i ∈ range p, orbit shortcut i n % 2 = oddSteps p n := by
  induction p generalizing n with
  | zero => simp [oddSteps]
  | succ p ih =>
    rw [sum_range_succ', oddSteps]
    simp only [orbit, ih]
    split <;> omega

theorem odd_count (h : Lap n p) : ∑ i ∈ vertices n p, i % 2 = oddSteps p n := by
  rw [vertices, sum_image h.simple]
  exact parity_sum n p

private theorem step_on_laps (h : Lap n p) (k : Lap z q)
    (hx : x ∈ vertices n p) (hy : y ∈ vertices z q) :
    scale (shortcut x) (shortcut y) + (x%2 : ℕ) + (flag x y : ℤ) =
    scale x y + (y%2 : ℕ) + (flag y x : ℤ) := by
  by_cases eq : x = y
  · simp [eq,scale,Nat.div_self (k.vertex_pos hy),Nat.div_self (k.vertex_pos (k.after hy))]
  exact scale_change
    ⟨h.vertex_pos hx,k.vertex_pos hy,h.unit_three hx,k.unit_three hy,eq⟩
    ⟨h.vertex_pos (h.after hx), k.vertex_pos (k.after hy),
      h.unit_three (h.after hx), k.unit_three (k.after hy),
      fun same => eq (periodic_track.inj (h.sub hx) (k.sub hy) same)⟩

/-- Count directed pairs, retaining the multiplicities of both projections. -/
def links (s t : Finset ℕ) := ∑ x ∈ s, ∑ y ∈ t, flag x y

/-- The signed excess of marks between two cycles is exactly the
determinant of their two clocks. No bound on the heights is required. -/
theorem determinant (h : Lap n p) (k : Lap z q) :
    q * oddSteps p n + links (vertices n p) (vertices z q) =
    p * oddSteps q z + links (vertices z q) (vertices n p) := by
  let s := vertices n p
  let t := vertices z q
  have all : ∑ x ∈ s, ∑ y ∈ t, (scale (shortcut x) (shortcut y) +
      (x%2 : ℕ) + (flag x y : ℤ)) =
      ∑ x ∈ s, ∑ y ∈ t, (scale x y + (y%2 : ℕ) + (flag y x : ℤ)) :=
    sum_congr rfl fun _ hx => sum_congr rfl fun _ hy => step_on_laps h k hx hy
  have rotate : ∑ x ∈ s, ∑ y ∈ t, scale (shortcut x) (shortcut y) =
      ∑ x ∈ s, ∑ y ∈ t, scale x y := by
    apply Eq.trans _ (permute h (fun x => ∑ y ∈ t, scale x y))
    exact sum_congr rfl fun _ _ => permute k _
  simp only [sum_add_distrib] at all
  rw [rotate, add_assoc, add_assoc (∑ x ∈ s, ∑ y ∈ t, scale x y)] at all
  have mark : ∑ x ∈ s, ∑ y ∈ t, (flag y x : ℤ) = ∑ y ∈ t, ∑ x ∈ s, (flag y x : ℤ) :=
    sum_comm
  have totals := add_left_cancel all
  rw [mark] at totals
  have cast : ∀ (a b : ℕ), Lap a b →
      ∑ i ∈ vertices a b, ((i%2 : ℕ) : ℤ) = oddSteps b a :=
    fun a b lap' => by exact_mod_cast odd_count lap'
  simp only [s,t,sum_const,nsmul_eq_mul,vertex_count h,vertex_count k,
    ← mul_sum,cast n p h,cast z q k] at totals
  unfold links
  exact_mod_cast totals

end Prefixes
end ConjectureLab.Collatz
