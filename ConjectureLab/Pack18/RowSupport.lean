module

public import ConjectureLab.Pack18.Probe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Packing one, two or three disjoint chords along a fixed probe -/
@[expose] public section
namespace ConjectureLab.Pack18.Wall.Stone
open ConjectureLab.PackingEndpoint
noncomputable section

def Paid (p : Stone) (L n ξ : ℝ) : Prop :=
  margin L+n+(p.tip.1-ξ)*p.s/p.c ≤ p.tip.2

def Pays (L h v : ℝ) (w P : Point) : Prop :=
  w.1*(margin L+h) + w.2*(margin L+v) ≤ dot w P

variable {p q r : Stone} {L ξ η : ℝ}

theorem gap (hp : Valid L p) (hq : Valid L q)
    (cp : p.across ξ) (cq : q.across ξ) (dis : Disjoint p.body q.body)
    (less : p.center ξ ≤ q.center ξ) : p.center ξ + 1 ≤ q.center ξ := by
  by_contra! bad
  let t := (p.center ξ + q.center ξ)/2
  have a : |t-p.center ξ| < 1/2 := abs_lt.mpr (by unfold t; constructor <;> linarith)
  have b : |t-q.center ξ| < 1/2 := abs_lt.mpr (by unfold t; constructor <;> linarith)
  exact Set.disjoint_left.mp dis (covers hp cp a) (covers hq cq b)

theorem row_one (hp : Valid L p) (cp : p.across ξ) : Paid p L 1 ξ :=
  tip_y hp (by linarith only [bottom hp cp])

theorem row_two (hp : Valid L p) (hq : Valid L q)
    (cp : p.across ξ) (cq : q.across ξ) (dis : Disjoint p.body q.body)
    (less : p.center ξ ≤ q.center ξ) : Paid q L 2 ξ :=
  tip_y hq (by linarith only [bottom hp cp,gap hp hq cp cq dis less])

theorem row_three (hp : Valid L p) (hq : Valid L q) (hr : Valid L r)
    (cp : p.across ξ) (cq : q.across ξ) (cr : r.across ξ)
    (pq : Disjoint p.body q.body) (pr : Disjoint p.body r.body) (qr : Disjoint q.body r.body)
    (l : p.center ξ ≤ r.center ξ) (k : q.center ξ ≤ r.center ξ) : Paid r L 3 ξ := by
  apply tip_y hr
  rcases le_total (p.center ξ) (q.center ξ) with d|d
  · linarith only [bottom hp cp,gap hp hq cp cq pq d,gap hq hr cq cr qr k]
  · linarith only [bottom hq cq,gap hq hp cq cp pq.symm d,gap hp hr cp cr pr l]

theorem pays_single {w : Point} {n low high : ℝ}
    (h : Valid L p) (hp : Paid p L n ξ) (ha : 0 < w.1)
    (hr : 0 < low) (lower : low ≤ w.2/w.1) (upper : w.2/w.1 ≤ high)
    (pos : 0 < p.s → p.s / ((1+p.c)*low) ≤ p.tip.1-ξ)
    (neg : p.s < 0 → p.tip.1-ξ ≤ p.c*(1+p.s/(1+p.c))/high) :
    Pays L 1 n w p.tip :=
  row_support ha h.pos h.unit hr lower upper pos neg (tip_x h) hp

theorem pays_double {w : Point} {h v : ℝ}
    (ha : 0 ≤ w.1) (hb : 0 ≤ w.2) (vert : Paid p L v ξ) (horiz : Paid p.turn L h η)
    (eq : w.2*(p.tip.1-ξ) = w.1*(p.tip.2-η)) : Pays L h v w p.tip := by
  unfold Paid at vert horiz
  rw [turn_tip] at horiz
  dsimp only [turn] at horiz
  have cancel := congrArg (fun a => a*(p.s/p.c)) eq
  simp only [mul_div_assoc, mul_neg,neg_div] at vert horiz
  unfold Pays dot
  linarith only [mul_le_mul_of_nonneg_left vert hb,mul_le_mul_of_nonneg_left horiz ha,cancel]

end
end ConjectureLab.Pack18.Wall.Stone
