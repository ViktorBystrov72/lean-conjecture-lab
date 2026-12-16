module

public import ConjectureLab.CollatzSparseLiftRoots
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The integer equation for a group member

The exact power of three dividing 2^c-1 fixes the level adjustment.
Each start has one small unit satisfying the equation. The equation
is also sufficient and recovers the length and upper-half flag.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive.TwoRuns.Lifts

open Frontier Finset

noncomputable section

variable {n m a b c x y z k h i j u v s t r d q w : ℕ}

variable {l : ℕ}

structure Gap (c j w : ℕ) : Prop where
  pos : 0 < c
  raw : 2^c-1=3^j*w
  unit : ¬3 ∣ w

theorem gap_exists (p : 0 < c) : ∃ j w, Gap c j w := by
  have v := Nat.one_lt_pow p.ne' (by decide : 1 < 2)
  obtain ⟨j,w,u,r⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show 2^c-1 ≠ 0 by omega) 3 (by decide)
  exact ⟨j,w,p,r,u⟩

theorem Gap.strict (g : Gap c j w) : 3^j*w < 2^c := by
  rw [← g.raw]
  exact Nat.sub_lt (Nat.two_pow_pos _) (by decide)

theorem Gap.jlt (g : Gap c j w) : j<c := by
  have p : 0 < w := by have := g.unit; omega
  have r := (Nat.le_mul_of_pos_right (3^j) p).trans_lt g.strict
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.pow_le_pow_left (by decide : 2≤3) _).trans_lt r)

theorem Gap.den (g : Gap c j w) : w < 2^(c-j) := by
  apply Nat.lt_of_mul_lt_mul_left (a:=2^j)
  rw [← pow_add,Nat.add_sub_of_le g.jlt.le]
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2≤3) _)).trans_lt g.strict

theorem Gap.even_shift (g : Gap c j w) (v : ℕ) :
    2^(n+k+1+c)*v=2^j*(2^(n+k+1)*(2^(c-j)*v)) := by
  rw [mul_left_comm,← mul_assoc (2^j),← pow_add,Nat.add_sub_of_le g.jlt.le,
    pow_add 2 (n+k+1),mul_assoc]

structure Cell (n k a c j l w x v : ℕ) : Prop where
  gap : Gap c j w
  depth : a=j+l
  pos : 0 < l
  size : x < 2^n
  room : a+c ≤ n
  eq : 2^(n+k+1+c)*v=3^l*(x+1)+2^a*w

theorem cell_exists (e : Excess n k x a c) (g : Gap c j w) (room : a+c ≤ n) :
    ∃ v, Cell n k a c j (a-j) w x v := by
  have lo := valuation_low (show Occurs n k a c from ⟨x,e⟩) (show 3^j ∣ 2^c-1 from ⟨w,g.raw⟩)
  have eq : 2^a*2^c=2^a+2^a*(3^j*w) := by
    rw [← g.raw,Nat.mul_sub_left_distrib,mul_one,Nat.add_sub_of_le
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))]
  have r := e.raw
  rw [eq,add_left_comm (3^a*(x+1))] at r
  have d := Nat.add_modEq_left_iff.mp r
  have pd : 3^a=3^j*3^(a-j) := by rw [← pow_add,Nat.add_sub_of_le lo.le]
  rw [pd,mul_assoc,mul_left_comm (2^a),← mul_add] at d
  obtain ⟨v,h⟩ := (Routing.pow32 _ _).symm.dvd_of_dvd_mul_left d
  exact ⟨v,g,by omega,by omega,e.size,room,h.symm⟩

theorem Cell.unit (p : Cell n k a c j l w x v) : ¬3 ∣ v := by
  intro div
  have d := dvd_mul_of_dvd_right div (2^(n+k+1+c))
  rw [p.eq] at d
  have dv : 3 ∣ 3^l*(x+1) := dvd_mul_of_dvd_left (dvd_pow_self 3 p.pos.ne') _
  exact unit_target a p.gap.unit (by omega)

theorem Cell.small (p : Cell n k a c j l w x v) : 2^(k+c+1)*v ≤ 3^l := by
  have m : 2^a*w < 2^n := by
    have h := p.gap.den.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
    apply (Nat.mul_lt_mul_of_pos_left h (Nat.two_pow_pos _)).trans_le
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) p.room
  have v1 := Nat.mul_le_mul_left (3^l) (show x+1 ≤ 2^n from p.size)
  have r := p.eq
  rw [show n+k+1+c=n+(k+c+1) by omega,pow_add 2 n] at r
  by_contra! bad
  have v2 := Nat.mul_le_mul_left (2^n) (show 3^l+1 ≤ 2^(k+c+1)*v from bad)
  linarith only [m,v1,v2,r]

theorem Cell.upper (p : Cell n k a c j l w x v) (room : a+c < n) :
    2^n < 2*(x+1) ↔ 3^l < 2^(k+c+2)*v := by
  have m : 2*(2^a*w) < 2^n := by
    have h := p.gap.den.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
    apply (Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left h (Nat.two_pow_pos a))
      (by decide : 0<2)).trans_le
    rw [← pow_add,← pow_succ']
    exact Nat.pow_le_pow_right (by decide) room
  have r := p.eq
  rw [show n+k+1+c=n+(k+c+1) by omega,pow_add 2 n] at r
  rw [show k+c+2=k+c+1+1 by omega,pow_succ]
  constructor
  · intro hi
    apply Nat.lt_of_mul_lt_mul_left (a:=2^n)
    have t := Nat.mul_lt_mul_of_pos_left hi (show 0 < (3:ℕ)^l by positivity)
    linarith only [t,r,Nat.zero_le (2^a*w)]
  intro hi
  have t := Nat.mul_le_mul_left (2^n) (show 3^l+1 ≤ 2^(k+c+1)*2*v from hi)
  apply Nat.lt_of_mul_lt_mul_left (a:=3^l)
  linarith only [t,r,m]

theorem Cell.realize (p : Cell n k a c j l w x v) :
    Excess n k x a c ∧
      a+trailing (orbit shortcut (a+c) x+1)=n+k+1+trailing v := by
  have lp := p.pos
  have ap : 0 < a := by rw [p.depth]; omega
  have an := p.room
  have pos : 0 < v := by have := p.unit; omega
  let b := n+k+1-a
  let y := 2^b*(3^j*v)-1
  have ye : y+1=2^b*(3^j*v) :=
    Nat.sub_add_cancel (show 0 < 2^b*(3^j*v) by positivity)
  have r := congrArg ((3^j : ℕ)*·) p.eq
  have pd : 3^j*3^l=3^a := by rw [← pow_add,p.depth]
  have t : 2^a+2^a*(3^j*w)=2^a*2^c := by
    rw [← p.gap.raw,Nat.mul_sub_left_distrib,mul_one,
      Nat.add_sub_of_le (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))]
  have f : 2^a*(2^c*y+1)=3^a*(x+1) := by
    rw [mul_left_comm,mul_add,← mul_assoc (3^j) (3^l),pd,mul_left_comm (3^j) (2^a),
      show n+k+1+c=a+c+b by unfold b; omega,pow_add 2 (a+c),pow_add 2 a,
      mul_assoc _ (2^b),← ye] at r
    linarith only [t,r]
  obtain ⟨word,last⟩ := Piece.of_formula f
  have px : 0 < x := by
    have d := (pow_dvd_pow 2 (show 1 ≤ a by omega)).trans word.divides
    rw [pow_one] at d
    omega
  refine ⟨⟨px,p.size,p.gap.pos,word,b,by unfold b; omega,3^j*v,by rwa [last]⟩,?_⟩
  obtain ⟨fact,odd⟩ := split_spec pos
  have eq : y+1=2^(b+trailing v)*(3^j*oddPart v) := by
    rw [ye,pow_add,mul_assoc,mul_left_comm (2^trailing v),← fact]
  have ou : 3^j*oddPart v%2=1 := by rw [Nat.mul_mod,odd,Nat.pow_mod]; simp
  rw [last,(split_eq eq ou).1]
  unfold b
  omega

theorem cell_of_unit (g : Gap c j w) (depth : a=j+l) (lp : 0 < l) (room : a+c ≤ n)
    (pos : 0 < v) (small : 2^(k+c+1)*v ≤ 3^l)
    (digit : 2^(n+k+1+c)*v ≡ 2^a*w [MOD 3^l]) :
    ∃ x, Cell n k a c j l w x v := by
  have lo : 2^a*w < 2^(n+k+1+c)*v := by
    apply (Nat.mul_lt_mul_of_pos_left
      (g.den.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))
      (Nat.two_pow_pos a)).trans_le
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by decide) (by omega)).trans (Nat.le_mul_of_pos_right _ pos)
  obtain ⟨X,eq⟩ := (Nat.modEq_iff_exists_eq_add lo.le).mp digit.symm
  have xp : 0 < X := by
    by_contra! bad
    rw [Nat.eq_zero_of_le_zero bad,mul_zero,add_zero] at eq
    exact lo.ne eq.symm
  have hi : X ≤ 2^n := by
    have z := Nat.mul_le_mul_left (2^n) small
    rw [← mul_assoc,← pow_add,show n+(k+c+1)=n+k+1+c by omega,eq,mul_comm (2^n)] at z
    exact Nat.le_of_mul_le_mul_left ((Nat.le_add_left _ _).trans z) (by positivity)
  refine ⟨X-1,g,depth,lp,by omega,room,?_⟩
  rwa [Nat.sub_add_cancel xp,add_comm (3^l*X)]

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive.TwoRuns.Lifts
