import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Scalar checks for the entire-graph classification

The two Jacobians, the equations for a missing end of an interval,
the signs of their cancellation, and the borderline estimates
in GRAPH_LAWS.md and GRAPH_TAILS.md. All variables are real.
-/

namespace OrourkeSofa.GraphLaws

theorem jacobian (k r y : ℝ) (hk : k ≠ 0) :
    (y*r/k^2)*(1/k^2) - (-1/k)*(k-2*r*y/k^3) = 1-r*y/k^4 := by
  field_simp
  ring

/-- The lengths in the first interval are 1-t and 1+t after scaling.
The second has only its negative end, of length 2w, where w = K z. -/
theorem mass (t p w z K : ℝ) (hw : w = K*z) (hk : K ≠ 0)
    (eq : (1+t)+(1-t)-p*((1+t)^2-(1-t)^2)/2 = 2*w+p*(2*w)^2/(2*K^2)) :
    1-p*t=w+p*z^2 := by
  rw [hw] at eq ⊢
  rw [show p*(2*(K*z))^2/(2*K^2)=2*p*z^2 by field_simp] at eq
  linarith only [eq]

theorem moment (t p w z K : ℝ) (hw : w = K*z) (hk : K ≠ 0)
    (law : 1-p*t=w+p*z^2)
    (eq : K*(((1+t)^2-(1-t)^2)/2-p*((1+t)^3+(1-t)^3)/3)
       = (2*w)^2/2+p*(2*w)^3/(3*K^2)) :
    3*(t-z)*(1-p*t)=p*(1+z^3) := by
  rw [hw] at eq law
  rw [show p*(2*(K*z))^3/(3*K^2)=8*p*K*z^3/3 by field_simp; ring] at eq
  apply mul_left_cancel₀ hk
  linear_combination 3 / 2 * eq - 3*K*z * law

theorem cancel (t p w z : ℝ)
    (law : 1-p*t=w+p*z^2) (mean : 3*(t-z)*(1-p*t)=p*(1+z^3)) :
    3*(1-p*t)*((1-t)-(w-z))=p*(3*(z^2+t*w)-1-z^3) := by
  linear_combination 3 * law - mean

private theorem middle (z : ℝ) (lo : 1/4 ≤ z) (hi : z ≤ 1/3) :
    1+z^3 < 9*z-15*z^2 := by
  have b := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)
  have c := mul_le_mul_of_nonneg_right hi (sq_nonneg z)
  have d := mul_nonneg (show 0 ≤ z by linarith) (sub_nonneg.mpr hi)
  linarith only [lo, hi, b, c, d]

private theorem smallMid (t w z : ℝ) (ht : z < t) (tu : t ≤ 1)
    (zp : 0 < z) (hl : 1-z^2 ≤ w*(1+t))
    (bad : 3*(z^2+t*w) ≤ 1+z^3) : t < 1/2 := by
  have tp := zp.trans ht
  have hz : z ≤ 1 := ht.le.trans tu
  have le : 2*t+3*z^2 ≤ 1+(1+t)*z^3 := by
    linarith only [mul_le_mul_of_nonneg_left hl tp.le,
      mul_le_mul_of_nonneg_right bad (show 0 ≤ 1+t by linarith)]
  have b : (1+t)*z^3 ≤ 2*z^2 := by
    have a := mul_le_mul_of_nonneg_right tu (show 0 ≤ z^3 by positivity)
    linarith only [a,mul_le_mul_of_nonneg_right hz (sq_nonneg z)]
  linarith only [le,b,sq_pos_of_pos zp]

theorem positive (t p w z : ℝ) (hp : 0 < p)
    (law : 1-p*t=w+p*z^2) (mean : 3*(t-z)*(1-p*t)=p*(1+z^3))
    (tu : t ≤ 1) (zp : 0 < z) (den : p*(1+t) ≤ 1)
    (cap : w ≤ 3*z) : w-z < 1-t := by
  have mp : 0 < 1-p*t := by linarith only [den,hp]
  have ht : z < t := by
    by_contra! h
    linarith only [mean,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) mp.le,
      show 0 < p*(1+z^3) by positivity]
  have tp := zp.trans ht
  have hl : 1-z^2 ≤ w*(1+t) := by
    linarith only [mul_le_mul_of_nonneg_right den (show 0 ≤ t+z^2 by positivity),
      congrArg (fun x => x*(1+t)) law]
  by_contra! hn
  have bad : 3*(z^2+t*w) ≤ 1+z^3 := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [cancel t p w z law mean,
      mul_nonpos_of_nonneg_of_nonpos mp.le (sub_nonpos.mpr hn)]
  have small := smallMid t w z ht tu zp hl bad
  have low : 1/4 < z := by linarith only [hn,cap,small]
  have wh : w ≤ 1 := by linarith only [law, mul_pos hp tp, mul_nonneg hp.le (sq_nonneg z)]
  have wl : 1/2+z < w := by linarith only [small,hn]
  have bl : w*(z+1-w) ≤ t*w :=
    mul_le_mul_of_nonneg_left (by linarith only [hn]) (by linarith only [wl,zp])
      |>.trans_eq (mul_comm w t)
  rcases le_total z (1/3) with h|h
  · linarith only [middle z low.le h, bad,bl,
      mul_nonneg (sub_nonneg.mpr cap) (show 0 ≤ w+2*z-1 by linarith only [wl,low])]
  · have le := mul_le_mul_of_nonneg_right (show z ≤ 1 by linarith) (sq_nonneg z)
    linarith only [bl,bad,le,h,sq_pos_of_pos zp,
      mul_nonneg (sub_nonneg.mpr wh) (show 0 ≤ w-z by linarith only [wl])]

theorem cutoff (t p w z : ℝ) (hp : 0 < p)
    (law : 1-p*t=w+p*z^2) (mean : 3*(t-z)*(1-p*t)=p*(1+z^3))
    (tu : t ≤ 1) (zp : 0 < z) (den : p*(1+t) ≤ 1)
    (endBound : 1-2*z ≤ t) : w < 3*z := by
  have mp : 0 < 1-p*t := by linarith only [den,hp]
  have ht : z < t := by
    by_contra! h
    linarith only [mean,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) mp.le,
      show 0 < p*(1+z^3) by positivity]
  have tp := zp.trans ht
  have hl : 1-z^2 ≤ w*(1+t) := by
    linarith only [mul_le_mul_of_nonneg_right den (show 0 ≤ t+z^2 by positivity),
      congrArg (fun x => x*(1+t)) law]
  by_contra! hn
  have bad : 3*(z^2+t*w) ≤ 1+z^3 := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [cancel t p w z law mean,
      mul_nonpos_of_nonneg_of_nonpos mp.le
        (show (1-t)-(w-z) ≤ 0 by linarith only [endBound,hn])]
  have small := smallMid t w z ht tu zp hl bad
  have low : 1/4 ≤ z := by linarith only [small,endBound]
  have hi : z ≤ 1/3 := by
    linarith only [hn,law,mul_pos hp tp,mul_nonneg hp.le (sq_nonneg z)]
  linarith only [middle z low hi,bad,mul_le_mul_of_nonneg_left hn tp.le,
    mul_le_mul_of_nonneg_right endBound zp.le]

theorem negative (t p w z : ℝ) (hp : p < 0)
    (law : 1-p*t=w+p*z^2) (mean : 3*(t-z)*(1-p*t)=p*(1+z^3))
    (mid : 2*z/3-1/3 ≤ t) (zp : 0 < z) (zu : z ≤ 2)
    (den : -p*(1-t) ≤ 1) (cap : w ≤ 2*z) : 1-t < w-z := by
  have tp : 0 ≤ t := by
    by_contra! ht
    have pm : -1 ≤ p := by linarith only [den,mul_pos_of_neg_of_neg hp ht]
    have small : 1+t ≤ w := by
      linarith only [law,mul_nonpos_of_nonpos_of_nonneg hp.le (sq_nonneg z),
        mul_le_mul_of_nonpos_right pm ht.le]
    have lo : 1/3 ≤ z := by linarith only [small,cap,mid,zp]
    have tmin : 0 ≤ t+z^2 := by linarith only [lo,mid,sq_nonneg (z-1/3)]
    have base : 1 ≤ w := by
      linarith only [law,mul_nonpos_of_nonpos_of_nonneg hp.le tmin]
    linarith only [base,cap,mid,ht]
  have base : 1 ≤ w := by
    linarith only [law,mul_nonpos_of_nonpos_of_nonneg hp.le
      (show 0 ≤ t+z^2 by positivity)]
  have lo : 1/2 ≤ z := by linarith only [base,cap]
  have wt : t ≤ t*w := by linarith only [mul_le_mul_of_nonneg_left base tp]
  have pos : 1+z^3 < 3*(z^2+t*w) := by
    rcases le_total z (3/5) with h|h
    · have eq : 3*(t-z)*(z^2+t*w) = (1-w)*(1+z^3) := by
        linear_combination (t+z^2)*mean - (3*t*(t-z)+(1+z^3))*law
      have ml : 1/4 ≤ z^2+t*w := by
        linarith only [sq_nonneg (z-1/2),lo,wt,tp]
      have zh : z^3 ≤ (3/5)^3 := by
        linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg z),
          mul_le_mul_of_nonneg_right h zp.le, h]
      have tl : 17/100 < t := by
        by_contra! ht
        have hw : -1/5 ≤ 1-w := by linarith only [h,cap]
        linarith only [eq,zh, mul_le_mul_of_nonneg_right hw
          (show 0 ≤ 1+z^3 by positivity),
          mul_le_mul_of_nonneg_right (show t-z ≤ -33/100 by linarith) (by linarith only [ml] : 0 ≤ z^2+t*w),ml]
      linarith only [tl,zh,wt,lo,sq_nonneg (z-1/2)]
    · have inc := mul_nonneg (sub_nonneg.mpr h)
        (show 0 ≤ 2+3*(z+3/5)-(z^2+z*(3/5)+(3/5)^2) by
          linarith only [zp, mul_le_mul_of_nonneg_right zu zp.le])
      linarith only [wt,mid,inc]
  by_contra! hn
  have mp : 0 < 1-p*t := by linarith only [mul_nonpos_of_nonpos_of_nonneg hp.le tp]
  linarith only [cancel t p w z law mean, mul_nonneg mp.le (sub_nonneg.mpr hn),
    mul_neg_of_neg_of_pos hp (sub_pos.mpr pos)]

theorem triangleMoment (s : ℝ) :
    1/2-s/3 ≤ 2/3*(1-s/2)^2 := by
  linarith only [sq_nonneg (1-s)]

theorem largeSide (l r K : ℝ) (hl : 0 < l) (hr : 0 < r) (hk : 0 < K)
    (bound : 18*r ≤ 13*l) (cap : 2*l*r ≤ K^2) : 2*r^2 < K*l := by
  have h : 2*r^3 < l^3 := by
    have a := mul_le_mul_of_nonneg_right bound (sq_nonneg r)
    have b := mul_le_mul_of_nonneg_right bound (mul_pos hr hl).le
    have c := mul_le_mul_of_nonneg_right bound (sq_nonneg l)
    linarith only [a,b,c,show 0 < l^3 by positivity]
  by_contra! hn
  linarith only [mul_self_le_mul_self (mul_pos hk hl).le hn,
    mul_le_mul_of_nonneg_right cap (sq_nonneg l),mul_lt_mul_of_pos_right h hr]

theorem equalEnds (r P : ℝ) (hr : 0 ≤ r) (hp : P ≤ 1)
    (eq : 2*P*(1-r+r^2)=3*(1-r)) :
    1/2 ≤ r ∧ P*r ≤ 1/2 := by
  have pos : 0 < 1-r+r^2 := by linarith only [sq_nonneg (r-1/2)]
  constructor
  · by_contra! h
    linarith only [eq,mul_le_mul_of_nonneg_right hp pos.le,
      mul_lt_mul_of_pos_left h (by linarith only [hr] : 0 < 1+r)]
  · apply le_of_mul_le_mul_right _ pos
    linarith only [congrArg (fun z => z*r) eq,sq_nonneg (2*r-1)]

theorem gapRate (r h s e : ℝ) (hh : 0 < h) (high : 9*r ≤ 20*h)
    (short : 0 ≤ s) (outer : 6*s ≤ 5) (err : e ≤ 1/20) :
    s^2*r+e*h < (5/3)*h := by
  have ss : s^2 ≤ (5/6:ℝ)^2 := by
    exact pow_le_pow_left₀ short (by linarith only [outer]) 2
  linarith only [hh,mul_le_mul_of_nonneg_left high (sq_nonneg s),
    mul_le_mul_of_nonneg_right ss hh.le,mul_le_mul_of_nonneg_right err hh.le]

theorem cornerChange (x y r u : ℝ) :
    (r+u)*x+(r-u)*y-((r+u)^2+(r-u)^2)/4 =
      r*(x+y)-r^2/2+u*(x-y)-u^2/2 := by ring

#print axioms jacobian
#print axioms mass
#print axioms moment
#print axioms cancel
#print axioms positive
#print axioms cutoff
#print axioms negative
#print axioms triangleMoment
#print axioms largeSide
#print axioms equalEnds
#print axioms gapRate
#print axioms cornerChange

end OrourkeSofa.GraphLaws
