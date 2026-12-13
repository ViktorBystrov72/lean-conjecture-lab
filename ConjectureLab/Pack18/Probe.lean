module

public import ConjectureLab.Pack18.Contact
public import ConjectureLab.Pack18.Wall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Unit chords inside a wall row -/
@[expose] public section
namespace ConjectureLab.Pack18.Wall
open Angle
noncomputable section

/-- A wall tile in a coordinate system where its first axis points almost
horizontally. Its sine may have either sign. -/
structure Stone where
  x : ℝ
  y : ℝ
  c : ℝ
  s : ℝ

namespace Stone

def tip (p : Stone) : Point := (p.x + (p.c-p.s)/2,p.y + (p.c+p.s)/2)
def center (p : Stone) (ξ : ℝ) := p.y+(ξ-p.x)*p.s/p.c
def dist (p : Stone) (z : Point) := gauge p.c p.s (z.1-p.x) (z.2-p.y)
def body (p : Stone) := {z : Point | p.dist z < 1/2}
def across (p : Stone) (ξ : ℝ) := |ξ-p.x| < (p.c-|p.s|)/2
def turn (p : Stone) : Stone := ⟨p.y,p.x,p.c,-p.s⟩

structure Valid (L : ℝ) (p : Stone) : Prop where
  pos : 0 < p.c
  unit : p.c^2+p.s^2 = 1
  left : margin L + (p.c+|p.s|)/2 ≤ p.x
  low : margin L + (p.c+|p.s|)/2 ≤ p.y

variable {p q : Stone} {L ξ : ℝ}

theorem Valid.turn (h : Valid L p) : Valid L p.turn :=
  ⟨h.pos,by simpa [Stone.turn] using h.unit,by simpa [Stone.turn] using h.low,
    by simpa [Stone.turn] using h.left⟩

theorem turn_tip (p : Stone) : p.turn.tip = (p.tip.2,p.tip.1) := by
  ext <;> simp [turn,tip,sub_eq_add_neg]

theorem turn_dist (p : Stone) (z : Point) : p.turn.dist z = p.dist (z.2,z.1) := by
  simp only [turn,dist,gauge,neg_mul,sub_neg_eq_add,← sub_eq_add_neg]
  exact max_comm _ _

theorem turn_apart (h : Disjoint p.body q.body) : Disjoint p.turn.body q.turn.body := by
  apply Set.disjoint_left.mpr
  intro z hz hz'
  simp only [body,Set.mem_ofPred_eq,turn_dist] at hz hz'
  have out := Set.disjoint_left.mp h
  exact out (a:=(z.2,z.1)) hz hz'

theorem at_tip (h : Valid L p) : p.dist p.tip ≤ 1/2 := by
  simp only [dist,tip,gauge,add_sub_cancel_left]
  rw [show p.c*((p.c-p.s)/2)+p.s*((p.c+p.s)/2)=1/2 by linear_combination h.unit/2,
    show p.c*((p.c+p.s)/2)-p.s*((p.c-p.s)/2)=1/2 by linear_combination h.unit/2]
  norm_num

theorem tip_x (h : Valid L p) : margin L + p.c + max 0 (-p.s) ≤ p.tip.1 := by
  dsimp only [tip]
  rw [add_max]
  exact max_le (by linarith only [h.left,le_abs_self p.s])
    (by linarith only [h.left,neg_le_abs p.s])

theorem chord (h : Valid L p) (probe : p.across ξ) (v : ℝ) (hv : |v| ≤ 1/2) :
    ∃ u, |u| < 1/2 ∧ p.dist (ξ,p.center ξ+v/p.c) = max |u| |v| ∧
      p.center ξ + v/p.c = p.y + p.s*u + p.c*v := by
  obtain ⟨u,hu,dx,dy⟩ := vertical_chord h.pos h.unit probe hv
  refine ⟨u,hu,?_,by unfold center; linarith only [dy]⟩
  simp only [dist,gauge,center]
  rw [show p.y+(ξ-p.x)*p.s/p.c+v/p.c-p.y=p.s*u+p.c*v by linarith only [dy],← dx]
  congr 2
  · linear_combination u * h.unit
  · linear_combination v * h.unit

theorem c_le (h : Valid L p) : p.c ≤ 1 := by
  nlinarith only [h.unit,sq_nonneg p.s,sq_nonneg (p.c-1)]

theorem covers (h : Valid L p) (probe : p.across ξ) {y : ℝ} (hy : |y-p.center ξ| < 1/2) :
    (ξ,y) ∈ p.body := by
  let v := (y-p.center ξ)*p.c
  have hv : |v| < 1/2 := by
    rw [show v=(y-p.center ξ)*p.c by rfl,abs_mul,abs_of_pos h.pos]
    exact (mul_le_of_le_one_right (abs_nonneg _) (c_le h)).trans_lt hy
  obtain ⟨u,hu,key,_⟩ := chord h probe v hv.le
  have eq : p.center ξ + v/p.c = y := by
    unfold v
    rw [mul_div_cancel_right₀ _ h.pos.ne',add_sub_cancel]
  rw [eq] at key
  change p.dist (ξ,y) < 1/2
  rw [key]
  exact max_lt hu hv

theorem bottom (h : Valid L p) (probe : p.across ξ) :
    margin L + 1/2 ≤ p.center ξ := by
  obtain ⟨u,hu,_,eq⟩ := chord h probe (-(1/2)) (by norm_num)
  have m : -(p.s*u) ≤ |p.s| *(1/2) := calc
    _ ≤ |p.s*u| := neg_le_abs _
    _ = |p.s| *|u| := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hu.le (abs_nonneg _)
  have d : (1:ℝ)/2 ≤ (1/2)/p.c := (le_div_iff₀ h.pos).mpr (by linarith only [c_le h])
  rw [neg_div] at eq
  linarith only [m,d,eq,h.low]

theorem tip_y (h : Valid L p) {y : ℝ} (up : y-1/2 ≤ p.center ξ) :
    y+(p.tip.1-ξ)*p.s/p.c ≤ p.tip.2 := by
  have hi := tip_level (x:=p.x) (y:=p.y) (ξ:=ξ) h.pos h.unit
  have d : (1:ℝ)/2 ≤ (1/2)/p.c := (le_div_iff₀ h.pos).mpr (by linarith only [c_le h])
  dsimp only [center,tip] at up ⊢
  linarith only [up,hi,d]

end Stone
end
end ConjectureLab.Pack18.Wall
