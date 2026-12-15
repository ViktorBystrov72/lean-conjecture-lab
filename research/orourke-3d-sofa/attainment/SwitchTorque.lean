import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Moment equations at a switch

We sum the four types of branches separately.  Each triple of
coordinates is the weighted sum of differences (outer minus inner)
for its type.  The lower height term contributes to two equations.
-/

namespace OrourkeSofa.SwitchTorque

abbrev V := ℝ × ℝ × ℝ

def cross (d n : V) : V :=
  (d.2.1*n.2.2-d.2.2*n.2.1,
   d.2.2*n.1-d.1*n.2.2,
   d.1*n.2.1-d.2.1*n.1)

def moment (X Z L U : V) : V :=
  cross X (1,0,0) + cross Z (0,0,-1) +
  cross L (0,-1,0) + cross U (0,1,0)

/-- No height contact is removed from the model in these equations. -/
theorem components (X Z L U : V) (eq : moment X Z L U = 0) :
    Z.2.1 = L.2.2-U.2.2 ∧ X.2.2 = -Z.1 ∧ U.1 = X.2.1+L.1 := by
  have a := congrArg Prod.fst eq
  have b := congrArg (fun v : V => v.2.1) eq
  have c := congrArg (fun v : V => v.2.2) eq
  simp [moment,cross] at a b c
  exact ⟨by linarith,by linarith,by linarith⟩

/-- The first implication, still allowing a lower height contact. -/
theorem upper_needed (X Z L U : V) (eq : moment X Z L U = 0)
    (c D tX tL tU : ℝ) (pc : 0 < c) (px : 0 < tX) (nl : 0 ≤ tL)
    (lo : c*tX ≤ X.2.1) (bottom : c*tL ≤ L.1) (size : |U.1| ≤ D*tU) :
    0 < U.1 ∧ c*(tX+tL) ≤ D*tU := by
  have f := (components X Z L U eq).2.2
  constructor <;> nlinarith only [lo,bottom,f,(abs_le.mp size).2,
    mul_pos pc px,mul_nonneg pc.le nl]

/-- Once the lower height branch is excluded, a vertical gap on
the upper height branches forces the other transverse contact. -/
theorem opposite_needed (X Z U : V) (eq : moment X Z 0 U = 0)
    (c D tX tU tZ : ℝ) (pc : 0 < c) (pd : 0 < D) (px : 0 < tX)
    (lo : c*tX ≤ |X.2.1|) (size : |U.1| ≤ D*tU)
    (gap : c*tU ≤ -U.2.2) (height : Z.2.1 ≤ D*tZ) :
    U.1 = X.2.1 ∧ 0 < tU ∧ 0 < Z.2.1 ∧ 0 < tZ ∧
    c*tX ≤ D*tU ∧ c*tU ≤ D*tZ := by
  obtain ⟨a,_,b⟩ := components X Z 0 U eq
  simp only [Prod.fst_zero,Prod.snd_zero,zero_sub,add_zero] at a b
  have u : c*tX ≤ D*tU := lo.trans (b ▸ size)
  have pu := pos_of_mul_pos_right ((mul_pos pc px).trans_le u) pd.le
  have z : c*tU ≤ Z.2.1 := a.symm ▸ gap
  have zpos := (mul_pos pc pu).trans_le z
  exact ⟨b,pu,zpos,pos_of_mul_pos_right (zpos.trans_le height) pd.le,u,z.trans height⟩

/-- More weight can be needed on Z even though its total weight
is bounded. The positive X weight may tend to zero. -/
theorem weight_ratio (X Z L U : V) (eq : moment X Z L U = 0)
    (k η ε tX tZ : ℝ) (ep : 0 < ε)
    (x : k*ε*tX ≤ |X.2.2|) (z : |Z.1| ≤ η*ε*tZ) :
    k*tX ≤ η*tZ := by
  rw [(components X Z L U eq).2.1,abs_neg] at x
  apply le_of_mul_le_mul_left _ ep
  nlinarith only [x,z]

#print axioms components
#print axioms upper_needed
#print axioms opposite_needed
#print axioms weight_ratio

end OrourkeSofa.SwitchTorque
