module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# An exact upper bound for packing 18 unit squares
The 18 frames come from research/pack-18-squares/layouts/hamalainen-exact.json.
The proof uses kernel reduction on integer data.
No invocation of a geometry program or an external solver is required.
-/

@[expose] public section
namespace ConjectureLab.Pack18

/-- An integer combination of 1 and √7. -/
structure Quad where
  a : ℤ
  b : ℤ
  deriving DecidableEq

namespace Quad

noncomputable def val (p : Quad) : ℝ := p.a + p.b * Real.sqrt 7

def add (p q : Quad) : Quad := ⟨p.a + q.a, p.b + q.b⟩
def neg (p : Quad) : Quad := ⟨-p.a, -p.b⟩
def mul (p q : Quad) : Quad :=
  ⟨p.a * q.a + 7 * p.b * q.b, p.a * q.b + p.b * q.a⟩
def twice (p : Quad) : Quad := p.add p

@[simp] theorem val_add (p q : Quad) : (p.add q).val = p.val + q.val := by
  simp only [val, add]
  push_cast
  ring

@[simp] theorem val_neg (p : Quad) : p.neg.val = -p.val := by
  simp only [val, neg]
  push_cast
  ring

@[simp] theorem val_mul (p q : Quad) : (p.mul q).val = p.val * q.val := by
  simp only [val, mul]
  push_cast
  have r := Real.sq_sqrt (show (0 : ℝ) ≤ 7 by norm_num)
  linear_combination -(p.b : ℝ) * q.b * r

@[simp] theorem val_twice (p : Quad) : p.twice.val = 2 * p.val := by
  rw [twice, val_add, two_mul]

def nn (p : Quad) : Bool :=
  if p.b < 0 then decide (0 ≤ p.a ∧ 7 * p.b ^ 2 ≤ p.a ^ 2)
  else decide (0 ≤ p.a ∨ p.a ^ 2 ≤ 7 * p.b ^ 2)

theorem nn_spec (p : Quad) : p.nn = true ↔ 0 ≤ p.val := by
  let a : ℝ := p.a
  let b : ℝ := p.b * Real.sqrt 7
  have bs : b ^ 2 = 7 * (p.b : ℝ) ^ 2 := by
    dsimp [b]
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7), mul_comm]
  unfold nn
  split
  · rename_i h
    have hb : b ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (by exact_mod_cast h.le) (Real.sqrt_nonneg _)
    rw [decide_eq_true_eq]
    change _ ↔ 0 ≤ a + b
    have aux : (0 ≤ p.a ∧ 7 * p.b ^ 2 ≤ p.a ^ 2) ↔
        (0 ≤ a ∧ (-b) ^ 2 ≤ a ^ 2) := by
      rw [neg_sq, bs]
      dsimp [a]
      norm_cast
    rw [aux]
    constructor
    · rintro ⟨ha, hsq⟩
      have hh := (sq_le_sq₀ (neg_nonneg.mpr hb) ha).mp hsq
      linarith only [hh]
    · intro hsum
      have ha : 0 ≤ a := by linarith only [hb, hsum]
      exact ⟨ha, (sq_le_sq₀ (neg_nonneg.mpr hb) ha).mpr (by linarith only [hsum])⟩
  · rename_i h
    have hb : 0 ≤ b := mul_nonneg (by exact_mod_cast le_of_not_gt h) (Real.sqrt_nonneg _)
    rw [decide_eq_true_eq]
    change _ ↔ 0 ≤ a + b
    have aux : (0 ≤ p.a ∨ p.a ^ 2 ≤ 7 * p.b ^ 2) ↔
        (0 ≤ a ∨ (-a) ^ 2 ≤ b ^ 2) := by
      rw [neg_sq, bs]
      dsimp [a]
      norm_cast
    rw [aux]
    by_cases ha : 0 ≤ a
    · exact iff_of_true (Or.inl ha) (add_nonneg ha hb)
    · rw [or_iff_right ha, sq_le_sq₀ (neg_nonneg.mpr (le_of_not_ge ha)) hb]
      constructor <;> intro hh <;> linarith only [hh]

def mag (p : Quad) : Quad := if p.nn then p else p.neg

@[simp] theorem val_mag (p : Quad) : p.mag.val = |p.val| := by
  unfold mag
  by_cases h : p.nn = true
  · rw [ite_eq_left h, abs_of_nonneg ((nn_spec p).mp h)]
  · rw [ite_eq_right h, val_neg, abs_of_neg (lt_of_not_ge (mt (nn_spec p).mpr h))]

def le (p q : Quad) : Bool := (q.add p.neg).nn
@[simp] theorem le_spec (p q : Quad) : p.le q = true ↔ p.val ≤ q.val := by
  rw [le, nn_spec, val_add, val_neg]
  constructor <;> intro h <;> linarith only [h]

end Quad

/-- A real centre and the first of two perpendicular unit directions. -/
structure Tile where
  x : ℝ
  y : ℝ
  c : ℝ
  s : ℝ

noncomputable def point (p : Tile) (u v : ℝ) : ℝ × ℝ :=
  (p.x + (p.c * u - p.s * v) / 2, p.y + (p.s * u + p.c * v) / 2)

def interior (p : Tile) : Set (ℝ × ℝ) :=
  {z | ∃ u v : ℝ, |u| < 1 ∧ |v| < 1 ∧ point p u v = z}

def isPacking (L : ℝ) (p : Fin 18 → Tile) : Prop :=
  (∀ i, (p i).c ^ 2 + (p i).s ^ 2 = 1) ∧
  (∀ i, ∀ u v : ℝ, |u| ≤ 1 → |v| ≤ 1 →
     (point (p i) u v).1 ∈ Set.Icc 0 L ∧ (point (p i) u v).2 ∈ Set.Icc 0 L) ∧
  (∀ i j, i ≠ j → Disjoint (interior (p i)) (interior (p j)))

theorem square_metric (p : Tile) (h : p.c ^ 2 + p.s ^ 2 = 1) (u v a b : ℝ) :
    ((point p u v).1 - (point p a b).1) ^ 2 + ((point p u v).2 - (point p a b).2) ^ 2 =
      ((u - a) ^ 2 + (v - b) ^ 2) / 4 := by
  simp only [point]
  linear_combination (((u - a) ^ 2 + (v - b) ^ 2) / 4) * h

/-- All four frame coordinates are stored at 16 times their true value. -/
structure Frame where
  x : Quad
  y : Quad
  c : Quad
  s : Quad

noncomputable def Frame.tile (p : Frame) : Tile :=
  ⟨p.x.val / 16, p.y.val / 16, p.c.val / 16, p.s.val / 16⟩

abbrev Axis := Quad × Quad
def east : Axis := (⟨1,0⟩, ⟨0,0⟩)
def north : Axis := (⟨0,0⟩, ⟨1,0⟩)

def along (a : Axis) (p : Frame) : Quad := (a.1.mul p.c).add (a.2.mul p.s)
def across (a : Axis) (p : Frame) : Quad := (a.2.mul p.c).add (a.1.mul p.s).neg
def rad (a : Axis) (p : Frame) : Quad := (along a p).mag.add (across a p).mag
def centre (a : Axis) (p : Frame) : Quad := ((a.1.mul p.x).add (a.2.mul p.y)).twice

noncomputable def project (a : Axis) (z : ℝ × ℝ) : ℝ := 32 * (a.1.val * z.1 + a.2.val * z.2)

theorem projected (a : Axis) (p : Frame) (u v : ℝ) :
    |project a (point p.tile u v) - (centre a p).val| ≤ max |u| |v| * (rad a p).val := by
  have form : project a (point p.tile u v) - (centre a p).val =
      u * (along a p).val + v * (across a p).val := by
    simp only [project, point, Frame.tile, centre, along, across, Quad.val_add, Quad.val_mul,
      Quad.val_neg, Quad.val_twice]
    ring
  rw [form, rad, Quad.val_add, Quad.val_mag, Quad.val_mag, mul_add]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))

theorem closed_projection (a : Axis) (p : Frame) {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    |project a (point p.tile u v) - (centre a p).val| ≤ (rad a p).val := by
  have pos : 0 ≤ (rad a p).val := by
    rw [rad, Quad.val_add, Quad.val_mag, Quad.val_mag]
    exact add_nonneg (abs_nonneg _) (abs_nonneg _)
  exact (projected a p u v).trans
    ((mul_le_mul_of_nonneg_right (max_le hu hv) pos).trans_eq (one_mul _))

/-- The wall test uses 32 H = 112 + 16 √7. -/
def wall (a : Axis) (p : Frame) : Bool :=
  (rad a p).le (centre a p) && ((centre a p).add (rad a p)).le ⟨112,16⟩

def fits (p : Frame) : Bool :=
  decide ((p.c.mul p.c).add (p.s.mul p.s) = ⟨256,0⟩) && wall east p && wall north p

def sep (a : Axis) (p q : Frame) : Bool :=
  (!(rad a p).neg.nn) && ((centre a p).add ((rad a p).add (rad a q))).le (centre a q)

theorem wall_sound (a : Axis) (p : Frame) (h : wall a p = true)
    {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    0 ≤ project a (point p.tile u v) ∧
      project a (point p.tile u v) ≤ 112 + 16 * Real.sqrt 7 := by
  simp only [wall, Bool.and_eq_true, Quad.le_spec, Quad.val_add] at h
  have right : (centre a p).val + (rad a p).val ≤ 112 + 16 * Real.sqrt 7 := by
    refine h.2.trans_eq ?_
    norm_num [Quad.val]
  have hp := abs_le.mp (closed_projection a p hu hv)
  constructor <;> linarith only [hp, h.1, right]

theorem fits_sound (p : Frame) (h : fits p = true) :
    (p.tile.c ^ 2 + p.tile.s ^ 2 = 1) ∧
    ∀ u v : ℝ, |u| ≤ 1 → |v| ≤ 1 →
      (point p.tile u v).1 ∈ Set.Icc 0 ((7 + Real.sqrt 7) / 2) ∧
      (point p.tile u v).2 ∈ Set.Icc 0 ((7 + Real.sqrt 7) / 2) := by
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at h
  constructor
  · have hnorm := congrArg Quad.val h.1.1
    rw [Quad.val_add, Quad.val_mul, Quad.val_mul] at hnorm
    have t : (⟨256,0⟩ : Quad).val = 256 := by norm_num [Quad.val]
    rw [t] at hnorm
    simp only [Frame.tile]
    linear_combination hnorm / 256
  · intro u v hu hv
    have hx := wall_sound east p h.1.2 hu hv
    have hy := wall_sound north p h.2 hu hv
    norm_num [project, east, north, Quad.val] at hx hy
    rw [Set.mem_Icc, Set.mem_Icc]
    constructor <;> constructor <;> linarith only [hx, hy]

theorem sep_sound (a : Axis) (p q : Frame) (h : sep a p q = true) :
    Disjoint (interior p.tile) (interior q.tile) := by
  obtain ⟨positive, gap⟩ := Bool.and_eq_true_iff.mp h
  have hr : 0 < (rad a p).val := by
    by_contra! hn
    have bad := (Quad.nn_spec (rad a p).neg).mpr (by rw [Quad.val_neg]; exact neg_nonneg.mpr hn)
    simp [bad] at positive
  rw [Quad.le_spec, Quad.val_add, Quad.val_add] at gap
  apply Set.disjoint_left.mpr
  rintro _ ⟨u,v,hu,hv,rfl⟩ ⟨w,t,hw,ht,eq⟩
  have first := (projected a p u v).trans_lt (mul_lt_mul_of_pos_right (max_lt hu hv) hr)
  rw [one_mul, abs_lt] at first
  have second := abs_le.mp (closed_projection a q hw.le ht.le)
  rw [eq] at second
  linarith only [first, second, gap]

def axes (p : Frame) : List Axis :=
  [(p.c, p.s), (p.s.neg, p.c), (p.c.neg, p.s.neg), (p.s, p.c.neg)]

def separated (p q : Frame) : Bool := (axes p ++ axes q).any (fun a => sep a p q)

def check (p : Fin 18 → Frame) : Bool :=
  decide ((∀ i, fits (p i) = true) ∧ (∀ i j, i < j → separated (p i) (p j) = true))

theorem check_sound (p : Fin 18 → Frame) (h : check p = true) :
    isPacking ((7 + Real.sqrt 7) / 2) (fun i => (p i).tile) := by
  obtain ⟨walls, pairs⟩ := of_decide_eq_true h
  refine ⟨fun i => (fits_sound _ (walls i)).1, fun i => (fits_sound _ (walls i)).2, ?_⟩
  have ordered (i j : Fin 18) (hij : i < j) :
      Disjoint (interior (p i).tile) (interior (p j).tile) := by
    obtain ⟨a, _, ha⟩ := List.any_eq_true.mp (pairs i j hij)
    exact sep_sound a _ _ ha
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact ordered i j hlt
  · exact (ordered j i hgt).symm

/-- Hämäläinen's packing, in the order of the JSON file. -/
def frames : Array Frame := #[
  ⟨⟨8,0⟩, ⟨8,0⟩, ⟨16,0⟩, ⟨0,0⟩⟩,
  ⟨⟨8,0⟩, ⟨24,0⟩, ⟨16,0⟩, ⟨0,0⟩⟩,
  ⟨⟨8,0⟩, ⟨40,0⟩, ⟨16,0⟩, ⟨0,0⟩⟩,
  ⟨⟨24,0⟩, ⟨8,0⟩, ⟨16,0⟩, ⟨0,0⟩⟩,
  ⟨⟨8,0⟩, ⟨48,8⟩, ⟨16,0⟩, ⟨0,0⟩⟩,
  ⟨⟨37,7⟩, ⟨9,5⟩, ⟨4,4⟩, ⟨-4,4⟩⟩,
  ⟨⟨41,3⟩, ⟨13,9⟩, ⟨4,4⟩, ⟨-4,4⟩⟩,
  ⟨⟨49,-3⟩, ⟨27,9⟩, ⟨4,4⟩, ⟨-4,4⟩⟩,
  ⟨⟨53,-7⟩, ⟨31,13⟩, ⟨4,4⟩, ⟨-4,4⟩⟩,
  ⟨⟨48,8⟩, ⟨48,8⟩, ⟨16,0⟩, ⟨0,0⟩⟩,
  ⟨⟨48,8⟩, ⟨32,8⟩, ⟨16,0⟩, ⟨0,0⟩⟩,
  ⟨⟨48,8⟩, ⟨16,8⟩, ⟨16,0⟩, ⟨0,0⟩⟩,
  ⟨⟨32,8⟩, ⟨48,8⟩, ⟨16,0⟩, ⟨0,0⟩⟩,
  ⟨⟨48,8⟩, ⟨8,0⟩, ⟨16,0⟩, ⟨0,0⟩⟩,
  ⟨⟨19,1⟩, ⟨47,3⟩, ⟨4,4⟩, ⟨-4,4⟩⟩,
  ⟨⟨15,5⟩, ⟨43,-1⟩, ⟨4,4⟩, ⟨-4,4⟩⟩,
  ⟨⟨7,11⟩, ⟨29,-1⟩, ⟨4,4⟩, ⟨-4,4⟩⟩,
  ⟨⟨3,15⟩, ⟨25,-5⟩, ⟨4,4⟩, ⟨-4,4⟩⟩]

def witness (i : Fin 18) : Frame := frames[i.val]'(by simp [frames])

set_option maxHeartbeats 4000000 in
theorem verified : check witness = true := by decide +kernel

theorem upper_bound :
    ∃ p : Fin 18 → Tile, isPacking ((7 + Real.sqrt 7) / 2) p :=
  ⟨fun i => (witness i).tile, check_sound witness verified⟩

end ConjectureLab.Pack18
