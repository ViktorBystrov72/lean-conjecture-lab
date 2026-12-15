import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# A fourth-order loss bound for inserting a transverse family of slab normals

The slope chart uses the row (s,t,1) divided by its norm. We bound the
diameter of the entire lost set in three volume-preserving coordinates.
This is the geometric enclosure in the first lemma of SLAB_STRIPS.md.
-/

namespace OrourkeSofa.SlabBridge

structure Point where
  x : ℝ
  y : ℝ
  z : ℝ

def L (s t : ℝ) (p : Point) : ℝ := p.z + s*p.x + t*p.y

noncomputable def w (s t : ℝ) : ℝ := Real.sqrt (1+s^2+t^2)

def Allowed (P : Set Point) (s t : ℝ) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, L s t a - L s t b ≤ w s t

def Lost (P : Set Point) (s t d : ℝ) (b : Point) : Prop :=
  b ∈ P ∧ ∃ a ∈ P, ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
    w s (t+θ*d) < L s (t+θ*d) a - L s (t+θ*d) b

lemma w_sq (s t : ℝ) : w s t ^ 2 = 1+s^2+t^2 := by
  unfold w
  apply Real.sq_sqrt
  nlinarith [sq_nonneg s, sq_nonneg t]

lemma w_one (s t : ℝ) : 1 ≤ w s t := by
  have h : 0 ≤ w s t := Real.sqrt_nonneg _
  nlinarith [w_sq s t, sq_nonneg s, sq_nonneg t]

lemma remainder (s t a b : ℝ) :
    w (s+a) (t+b) ≤ w s t + (s*a+t*b) / w s t + (a^2+b^2)/2 := by
  have pos : 0 < w s t := lt_of_lt_of_le zero_lt_one (w_one s t)
  apply le_of_mul_le_mul_left _ pos
  rw [mul_add, mul_add, mul_div_cancel₀ _ pos.ne']
  nlinarith only [w_sq (s+a) (t+b), w_sq s t,
    sq_nonneg (w (s+a) (t+b) - w s t),
    mul_nonneg (sub_nonneg.mpr (w_one s t)) (add_nonneg (sq_nonneg a) (sq_nonneg b))]

lemma chord (s t d θ : ℝ) (h : 0 < θ) (k : θ < 1) :
    (1-θ)*w s t + θ*w s (t+d) - w s (t+θ*d) ≤ θ*(1-θ)*d^2/2 := by
  let m := (1-θ)*w s t + θ*w s (t+d)
  let u := w s (t+θ*d)
  have pos : 0 ≤ θ*(1-θ) := mul_nonneg h.le (by linarith)
  have eq : m^2-u^2 =
      θ*(1-θ)*(d^2-(w s (t+d) - w s t)^2) := by
    dsimp [m,u]
    linear_combination (1-θ) * w_sq s t + θ * w_sq s (t+d) - w_sq s (t+θ*d)
  have lo : 1 ≤ u := w_one _ _
  change m-u ≤ _
  rcases le_total m u with hn|hn
  · linarith [mul_nonneg pos (sq_nonneg d)]
  · nlinarith only [eq, mul_nonneg pos (sq_nonneg (w s (t+d) - w s t)),
      mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ m+u-2 by linarith)]

lemma endpoints (s t d θ : ℝ) (h : 0 < θ) (k : θ < 1) (a b : Point)
    (ha : L s t a - L s t b ≤ w s t)
    (hb : L s (t+d) a - L s (t+d) b ≤ w s (t+d))
    (bad : w s (t+θ*d) < L s (t+θ*d) a - L s (t+θ*d) b) :
    w s t - d^2/2 ≤ L s t a - L s t b ∧
    w s (t+d) - d^2/2 ≤ L s (t+d) a - L s (t+d) b := by
  have eq : (1-θ)*(L s t a - L s t b) + θ*(L s (t+d) a - L s (t+d) b) =
      L s (t+θ*d) a - L s (t+θ*d) b := by unfold L; ring
  have u : 0 < 1-θ := by linarith
  have r := chord s t d θ h k
  constructor
  · apply le_of_mul_le_mul_left _ u
    nlinarith only [r,bad,eq,mul_le_mul_of_nonneg_left hb h.le, sq_nonneg ((1-θ)*d)]
  · apply le_of_mul_le_mul_left _ h
    nlinarith only [r,bad,eq,mul_le_mul_of_nonneg_left ha u.le, sq_nonneg (θ*d)]

lemma witness {P : Set Point} {s t d : ℝ} {b : Point}
    (p₀ : Allowed P s t) (p₁ : Allowed P s (t+d)) (lost : Lost P s t d b) :
    ∃ a ∈ P, w s t - d^2/2 ≤ L s t a - L s t b ∧
      w s (t+d) - d^2/2 ≤ L s (t+d) a - L s (t+d) b := by
  obtain ⟨hb,a,ha,θ,h,k,bad⟩ := lost
  exact ⟨a,ha,endpoints s t d θ h k a b (p₀ a ha b hb) (p₁ a ha b hb) bad⟩

end OrourkeSofa.SlabBridge

namespace OrourkeSofa.SlabBridge

lemma tangent (s t d : ℝ) : w s t + t*d / w s t ≤ w s (t+d) := by
  have pos : 0 < w s t := lt_of_lt_of_le zero_lt_one (w_one s t)
  apply le_of_mul_le_mul_left _ pos
  rw [mul_add, mul_div_cancel₀ _ pos.ne']
  have eq : (w s t * w s (t+d))^2 - (w s t * w s t + t*d)^2 = d^2*(1+s^2) := by
    rw [mul_pow, ← sq, w_sq s t, w_sq s (t+d)]
    ring
  have lo := mul_pos pos (lt_of_lt_of_le zero_lt_one (w_one s (t+d)))
  nlinarith only [eq,lo,mul_nonneg (sq_nonneg d) (show 0 ≤ 1+s^2 by nlinarith [sq_nonneg s])]

lemma horizontal {s t d K : ℝ} {a b : Point} (hd : 0 < d)
    (plus : ℝ) (minus : ℝ) (hp : |plus| ≤ K) (hm : |minus| ≤ K)
    (lo₀ : w s t - d^2 ≤ L s t a - L s t b)
    (hi₀ : L s t a - L s t b ≤ w s t)
    (lo₁ : w s (t+d) - d^2 ≤ L s (t+d) a - L s (t+d) b)
    (hi₁ : L s (t+d) a - L s (t+d) b ≤ w s (t+d))
    (right : L (s+d) (t+plus*d) a - L (s+d) (t+plus*d) b ≤ w (s+d) (t+plus*d))
    (left : L (s+(-d)) (t+minus*d) a - L (s+(-d)) (t+minus*d) b ≤ w (s+(-d)) (t+minus*d)) :
    |a.x-b.x-s/w s t| ≤ (3+3*K+K^2)*d/2 := by
  have vlo := tangent s t d
  have vhi := remainder s t 0 d
  rw [add_zero, mul_zero, zero_add, zero_pow (by decide : 2 ≠ 0), zero_add] at vhi
  have vt : |d*(a.y-b.y-t/w s t)| ≤ 3*d^2/2 := by
    rw [abs_le, mul_sub, ← mul_div_assoc, mul_comm d t]
    unfold L at lo₀ hi₀ lo₁ hi₁
    constructor <;> nlinarith only [vlo,vhi,lo₀,hi₀,lo₁,hi₁,sq_nonneg d]
  have side (e k : ℝ) (ek : e^2 = d^2) (hk : |k| ≤ K)
      (ok : L (s+e) (t+k*d) a - L (s+e) (t+k*d) b ≤ w (s+e) (t+k*d)) :
      e*(a.x-b.x-s/w s t) ≤ (3+3*K+K^2)*d^2/2 := by
    have u := remainder s t e (k*d)
    have j : |k*(d*(a.y-b.y-t/w s t))| ≤ K*(3*d^2/2) := by
      rw [abs_mul]
      exact mul_le_mul hk vt (abs_nonneg _) ((abs_nonneg _).trans hk)
    have gj := (abs_le.mp j).1
    have scale : (k*d)^2 ≤ K^2*d^2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith [sq_abs k, abs_nonneg k])
        (sq_nonneg d)
    have r : (s*e+t*(k*d))/w s t = e*(s/w s t) + k*(d*(t/w s t)) := by ring
    rw [r] at u
    unfold L at ok lo₀
    nlinarith only [gj,u,ok,lo₀,ek,scale]
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_left _ hd
    nlinarith only [side (-d) minus (by ring) hm left]
  · apply le_of_mul_le_mul_left _ hd
    nlinarith only [side d plus rfl hp right]


/-- The widths in two projected coordinates are first order, and in the
baseline support coordinate they are second order. -/
theorem enclosure {P : Set Point} {s t d K plus minus : ℝ} {b c : Point}
    (hd : 0 < d) (hp : |plus| ≤ K) (hm : |minus| ≤ K)
    (p₀ : Allowed P s t) (p₁ : Allowed P s (t+d))
    (right : Allowed P (s+d) (t+plus*d)) (left : Allowed P (s+(-d)) (t+minus*d))
    (lost_b : Lost P s t d b) (lost_c : Lost P s t d c) :
    |L s t b - L s t c| ≤ d^2/2 ∧ |b.y-c.y| ≤ d ∧ |b.x-c.x| ≤ (3+3*K+K^2)*d := by
  obtain ⟨a,ha,ab₀,ab₁⟩ := witness p₀ p₁ lost_b
  obtain ⟨u,hu,uc₀,uc₁⟩ := witness p₀ p₁ lost_c
  have hb := lost_b.1
  have hc := lost_c.1
  have ac₀ := p₀ a ha c hc
  have ac₁ := p₁ a ha c hc
  have ub₀ := p₀ u hu b hb
  have ub₁ := p₁ u hu b hb
  have h₀ : |L s t b - L s t c| ≤ d^2/2 := by
    rw [abs_le]
    constructor <;> linarith only [ab₀,uc₀,ac₀,ub₀]
  have h₁ : |L s (t+d) b - L s (t+d) c| ≤ d^2/2 := by
    rw [abs_le]
    constructor <;> linarith only [ab₁,uc₁,ac₁,ub₁]
  refine ⟨h₀,?_,?_⟩
  · rw [abs_le] at h₀ h₁ ⊢
    unfold L at h₀ h₁
    constructor <;> apply le_of_mul_le_mul_left _ hd <;> nlinarith only [h₀.1,h₀.2,h₁.1,h₁.2]
  · have xb := horizontal hd plus minus hp hm
        (by nlinarith only [ab₀,sq_nonneg d]) (p₀ a ha b hb)
        (by nlinarith only [ab₁,sq_nonneg d]) (p₁ a ha b hb)
        (right a ha b hb) (left a ha b hb)
    have xc := horizontal hd plus minus hp hm
        (by linarith only [ab₀,uc₀,ub₀]) ac₀
        (by linarith only [ab₁,uc₁,ub₁]) ac₁
        (right a ha c hc) (left a ha c hc)
    rw [abs_le] at xb xc ⊢
    constructor <;> linarith only [xb.1,xb.2,xc.1,xc.2]

#print axioms enclosure
end OrourkeSofa.SlabBridge
