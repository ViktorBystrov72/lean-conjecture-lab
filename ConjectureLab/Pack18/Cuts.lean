module

public import ConjectureLab.Pack18.Symmetry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Closed cuts and their exact images under reflection

Coordinates use millionths of a side. An angle threshold is a fraction in
the half-angle chart. The homogeneous form also handles the chart endpoints.
-/
@[expose] public section
namespace ConjectureLab.Pack18

inductive Test where
  | x (i : Mark) (n : Int)
  | y (i : Mark) (n : Int)
  | angle (i : Mark) (n d : Int)
  deriving DecidableEq

structure Cut where
  test : Test
  upper : Bool
  deriving DecidableEq

abbrev Region := List Cut

namespace Test

noncomputable def val (p : Mark → Pose) : Test → ℝ
  | .x i n => (p i).x * 1000000 - n
  | .y i n => (p i).y * 1000000 - n
  | .angle i n d => (p i).t * d - n

def next (s : Mirror) : Test → Test
  | .x i n =>
    match s with
    | .swap => .y (s.perm i) n
    | .flipX => .x (s.perm i) (4822876-n)
    | .flipY => .x (s.perm i) n
  | .y i n =>
    match s with
    | .swap => .x (s.perm i) n
    | .flipY => .y (s.perm i) (4822876-n)
    | .flipX => .y (s.perm i) n
  | .angle i n d => .angle (s.perm i) (d-n) (d+n)

def reverses (s : Mirror) : Test → Bool
  | .x _ _ => s == .flipX
  | .y _ _ => s == .flipY
  | .angle _ _ _ => true

/-- When both tests are at the same point, t has the smaller threshold. -/
def before : Test → Test → Bool
  | .x i n, .x j m | .y i n, .y j m => i == j && n ≤ m
  | .angle i n d, .angle j k e => i == j && 0 < d && 0 < e && n*e ≤ k*d
  | _, _ => false

theorem before_sound {a b : Test} {p : Mark → Pose} (ok : before a b = true) :
    (a.val p ≤ 0 → b.val p ≤ 0) ∧ (0 ≤ b.val p → 0 ≤ a.val p) := by
  cases a <;> cases b <;>
    simp only [before,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Bool.false_eq_true] at ok
  case x.x i n j m =>
    obtain ⟨rfl,le⟩ := ok
    have hh : (n:ℝ) ≤ m := by exact_mod_cast le
    simp only [val]
    constructor <;> intro h <;> linarith only [hh,h]
  case y.y i n j m =>
    obtain ⟨rfl,le⟩ := ok
    have hh : (n:ℝ) ≤ m := by exact_mod_cast le
    simp only [val]
    constructor <;> intro h <;> linarith only [hh,h]
  case angle.angle i n d j k e =>
    obtain ⟨⟨⟨rfl,hd⟩,he⟩,le⟩ := ok
    have hh : (n:ℝ)*e ≤ (k:ℝ)*d := by exact_mod_cast le
    have pd : (0:ℝ) < d := by exact_mod_cast hd
    have pe : (0:ℝ) < e := by exact_mod_cast he
    simp only [val]
    constructor
    · intro h
      apply le_of_mul_le_mul_left _ pd
      linarith only [hh, mul_le_mul_of_nonneg_left h pe.le]
    · intro h
      apply le_of_mul_le_mul_left _ pe
      linarith only [hh, mul_le_mul_of_nonneg_left h pd.le]

/-- The reflected signed slack changes by a known sign and a positive factor. -/
theorem map_val {p : Mark → Pose} (ht : ∀ i, (p i).t ∈ Set.Icc (0:ℝ) 1)
    (s : Mirror) (a : Test) :
    ∃ r : ℝ, 0 < r ∧ (a.next s).val (s.reindex p) * r =
      if a.reverses s then -a.val p else a.val p := by
  cases a with
  | x i n =>
    refine ⟨1,one_pos,?_⟩
    cases s <;> simp [next,Mirror.reindex,Mirror.move,Mirror.pointMap,Mirror.inv,
      val,reverses,U]; ring
  | y i n =>
    refine ⟨1,one_pos,?_⟩
    cases s <;> simp [next,Mirror.reindex,Mirror.move,Mirror.pointMap,Mirror.inv,
      val,reverses,U]; ring
  | angle i n d =>
    have hp : 0 < 1 + (p i).t := by linarith only [(ht i).1]
    refine ⟨(1+(p i).t)/2,half_pos hp,?_⟩
    simp only [next,val,Mirror.reindex,Mirror.inv,Mirror.move,reverses,ite_true]
    push_cast
    field_simp
    ring

end Test

def Cut.Holds (p : Mark → Pose) (c : Cut) : Prop :=
  if c.upper then c.test.val p ≤ 0 else 0 ≤ c.test.val p

def Cut.push (s : Mirror) (c : Cut) : Cut :=
  ⟨c.test.next s, if c.test.reverses s then !c.upper else c.upper⟩

def Cut.entails (src dst : Cut) : Bool :=
  src.upper == dst.upper &&
    (if src.upper then src.test.before dst.test else dst.test.before src.test)

theorem Cut.entails_sound {p : Mark → Pose} {src dst : Cut}
    (ok : src.entails dst = true) (h : src.Holds p) : dst.Holds p := by
  rcases src with ⟨a,u⟩
  rcases dst with ⟨b,v⟩
  simp only [entails,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨rfl,ok⟩ := ok
  cases u <;> simp only [Holds,Bool.false_eq_true,↓reduceIte] at ok h ⊢
  · exact (Test.before_sound ok).2 h
  · exact (Test.before_sound ok).1 h

theorem Cut.push_sound {p : Mark → Pose} {c : Cut}
    (ht : ∀ i, (p i).t ∈ Set.Icc (0:ℝ) 1) (s : Mirror) (hc : c.Holds p) :
    (c.push s).Holds (s.reindex p) := by
  obtain ⟨r,hr,e⟩ := Test.map_val ht s c.test
  unfold Holds at hc ⊢
  unfold push
  cases h : c.upper <;> cases h' : c.test.reverses s <;>
    simp only [h,h',Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte] at hc e ⊢
  all_goals apply le_of_mul_le_mul_right _ hr; linarith only [hc,e]

def Satisfies (p : Mark → Pose) (cs : Region) : Prop :=
  ∀ c ∈ cs, c.Holds p

theorem Satisfies.push {p : Mark → Pose} {cs : Region}
    (ht : ∀ i, (p i).t ∈ Set.Icc (0:ℝ) 1) (s : Mirror) (h : Satisfies p cs) :
    Satisfies (s.reindex p) (cs.map (Cut.push s)) := by
  intro c hc
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  exact Cut.push_sound ht s (h _ hd)

end ConjectureLab.Pack18
