import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Scalar steps in PINCHED_GATE.md. The continuous passage problem, the
integrals and the interval covers are separate.
-/

namespace OrourkeSofa.PinchedGate

theorem common (u v n X d f g : ℝ) (v0 : 0 < v) (n0 : 0 ≤ n)
    (x0 : 0 ≤ X) (d0 : 0 < d) (eq : u*f + v*g + n = -d*X) :
    (u/v)*f + g ≤ 0 := by
  have h : u*f + v*g ≤ 0 := by linarith [mul_nonneg d0.le x0]
  rw [div_mul_eq_mul_div, ← le_neg_iff_add_nonpos_right, div_le_iff₀ v0]
  linarith

theorem separation (a b h : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 1 ≤ a*b) :
    8 ≤ (1+a)^2 + (1+b)^2 + h^2 := by
  have h1 : 2 ≤ a+b := by nlinarith [sq_nonneg (a-b)]
  nlinarith [sq_nonneg (a-b), sq_nonneg h]

theorem upperWitness (s c d v t : ℝ) (s0 : 0 < s) (t0 : t ≤ 0)
    (one : 0 ≤ c+s*t ∨ 0 ≤ d+v*t) (v0 : 0 < v) : 0 ≤ c ∨ 0 ≤ d := by
  rcases one with q|q
  · left
    linarith [mul_nonpos_of_nonneg_of_nonpos s0.le t0]
  · right
    linarith [mul_nonpos_of_nonneg_of_nonpos v0.le t0]

theorem normalIdentities (q p R S C E : ℝ)
    (h0 : 1+p*q ≠ 0)
    (hc : C*(1+p*q)=S+p*R) (he : E*(1+p*q)=R-q*S) :
    E+q*C=R ∧ C-p*E=S := by
  constructor
  · apply mul_right_cancel₀ h0
    linarith only [he, congrArg (fun a => q*a) hc]
  · apply mul_right_cancel₀ h0
    linarith only [hc, congrArg (fun a => p*a) he]

theorem change (q p R S C E X T V : ℝ) (hr : E+q*C=R) (hs : C-p*E=S) :
    let y := C*X+T
    let u := E*X+V
    (-R*X+q*y+u=V+q*T) ∧ S*X-y+p*u=p*V-T ∧
      X+C*y+E*u=(1+C^2+E^2)*X+C*T+E*V := by
  dsimp
  rw [← hr, ← hs]
  constructor
  · ring
  constructor <;> ring

theorem slopes (q p R S C E : ℝ) (hp : p=q+R*S)
    (hr : E+q*C=R) (hs : C-p*E=S) :
    C-q*E=S+R*S*E ∧ p*C+E=R+R*S*C := by
  constructor
  · linarith only [hs, congrArg (fun a => a*E) hp]
  · linarith only [hr, congrArg (fun a => a*C) hp]

theorem cap (q p N M k l T V : ℝ)
    (hk : k*(l*M+p*N)=N-l*q*M) :
    l*M*(V+q*T)+N*(p*V-T)=(l*M+p*N)*(V-k*T) := by
  linarith only [congrArg (fun a => a*T) hk]

theorem signs (q p N M k l : ℝ)
    (hk : k*(l*M+p*N)=N-l*q*M) :
    (q+k)*(l*M+p*N)=N*(1+p*q) ∧
      (1-p*k)*(l*M+p*N)=l*M*(1+p*q) := by
  constructor
  · linarith
  · linarith only [congrArg (fun a => p*a) hk]

theorem first (q k T V : ℝ) (hk : 0 < q+k)
    (h : V ≤ k*T) (f : 0 ≤ V+q*T) : 0 ≤ T := by
  by_contra! t
  linarith [mul_neg_of_pos_of_neg hk t]

theorem second (p k T V : ℝ) (hp : 0 ≤ p) (hk : 0 < 1-p*k)
    (h : V ≤ k*T) (g : 0 ≤ p*V-T) : T ≤ 0 := by
  by_contra! t
  linarith [mul_pos hk t, mul_le_mul_of_nonneg_left h hp]

theorem pointOnSecond (M p k C X T V : ℝ)
    (hp : 0 ≤ p) (hk : 0 < 1-p*k) (hc : 0 ≤ C) (hx : X ≤ 1)
    (h : V ≤ k*T) (g : p*V-T=M) (y : -1 ≤ T+C*X) :
    V*(1-p*k) ≤ -k*M ∧ M ≤ (1+C)*(1-p*k) := by
  constructor
  · linarith only [h, congrArg (fun a => k*a) g]
  · have e : -T ≤ 1+C := by linarith [mul_le_mul_of_nonneg_left hx hc]
    linarith [mul_le_mul_of_nonneg_right e hk.le, mul_le_mul_of_nonneg_left h hp]

theorem share (d a h x e b δ : ℝ) (hd : 0 < d+δ)
    (old : a ≤ d*h) (new : (d+δ)*x ≤ a+e) (shift : e-δ*h ≤ (d+δ)*b) :
    x ≤ h+b := by
  by_contra! c
  linarith only [old, new, shift, mul_lt_mul_of_pos_left c hd]

theorem secant (v t a b k : ℝ) (hv : 0 < v) (hi : t ≤ v)
    (slope : 2*v*k ≤ b-a) :
    ((v-t)*a+(v+t)*b)/(2*v) ≤ b+k*(t-v) := by
  have h : 0 ≤ v-t := by linarith
  rw [div_le_iff₀ (by linarith : 0 < 2*v)]
  linarith only [mul_le_mul_of_nonneg_right slope h]

#print axioms common
#print axioms separation
#print axioms upperWitness
#print axioms normalIdentities
#print axioms change
#print axioms slopes
#print axioms cap
#print axioms signs
#print axioms first
#print axioms second
#print axioms pointOnSecond
#print axioms share
#print axioms secant

end OrourkeSofa.PinchedGate
