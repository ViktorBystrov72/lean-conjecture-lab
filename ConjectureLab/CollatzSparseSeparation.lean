module

public import ConjectureLab.CollatzSparseClosed
public import ConjectureLab.CollatzMarkerSize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Relative separation from a dyadic multiple of the starting value

Take a shortcut word of length t and let p = t+r > 0. Compare its
endpoint with 2^r times the start. The two-logarithm bound forces
separation on the decreasing side unless a true input is small.
The increasing side always has separation. No record hypothesis is used.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse

variable {x y p u t r l k d W m i j s : ℕ}

/-- The integer inequalities expressing the sign and a relative gap. -/
def Separated (p r x y u : ℕ) : Prop :=
  (3^u < 2^p ∧ 32*p^15*y + 2^r*x < 32*p^15*(2^r*x)) ∨
  (2^p < 3^u ∧ 32*p^15*(2^r*x) + 2^r*x < 32*p^15*y)

private theorem scaled_decrease {a A B X : ℕ} (pa : 1 ≤ a) (px : 0 < X)
    (gap : X + 17*a*B ≤ 17*a*X)
    (charge : 48*a*A ≤ 48*a*B + A) : 32*a*A + X < 32*a*X := by
  have lower : A < X := by
    by_contra! le
    obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le pa
    nlinarith only [px,gap,charge,le,Nat.mul_le_mul_left h le]
  linarith only [px,gap,charge,lower]

private theorem scaled_gap (pp : 0 < p) (lo : 3^u < 2^p) (x : ℕ) :
    2^p*x + 17*p^15*(3^u*x) ≤ 17*p^15*(2^p*x) := by
  have e : Markers.gap p u + 3^u = 2^p := Nat.sub_add_cancel lo.le
  have aux : 2^p ≤ 17*p^15*Markers.gap p u := by
    have one : 1 ≤ p^15 := Nat.pow_pos pp
    nlinarith only [e,Markers.polynomial_gap pp lo,Nat.mul_le_mul_right (Markers.gap p u) one]
  have a := Nat.mul_le_mul_right x aux
  have b := congrArg (fun z => 17*p^15*(z*x)) e
  nlinarith only [a,b]

private theorem scaled_charge (pp : 0 < p) (tp : t ≤ p)
    (high : ∀ i < t, 16*p^16 ≤ orbit shortcut i x) :
    48*p^15*(2^t*orbit shortcut t x) ≤
      48*p^15*(3^oddSteps t x*x) + 2^t*orbit shortcut t x := by
  have lo : 3^oddSteps t x*x ≤ 2^t*orbit shortcut t x := by
    rw [evaluate]
    exact Nat.le_add_right _ _
  have o := Nat.mul_le_mul_right (2^t*orbit shortcut t x) ((oddSteps_le t x).trans tp)
  apply Nat.le_of_mul_le_mul_left _ pp
  nlinarith only [Markers.segment_charge high,lo,o]

/-- If the main multiplier is below one, failure of strict separation
forces a small true input, possibly the initial state. -/
theorem small_of_close (px : 0 < x) (pp : 0 < p) (len : t+r=p)
    (lo : 3^oddSteps t x < 2^p)
    (near : 32*p^15*(2^r*x) ≤ 32*p^15*orbit shortcut t x + 2^r*x) :
    ∃ i < t, orbit shortcut i x < 16*p^16 := by
  by_contra! high
  have a := scaled_decrease (Nat.pow_pos pp : 1 ≤ p^15)
    (by positivity : 0 < 2^p*x) (scaled_gap pp lo x) (scaled_charge pp (by omega) high)
  have b := Nat.mul_le_mul_left (2^t) near
  rw [← len,pow_add] at a
  rw [← len] at b
  nlinarith only [a,b]

/-- On the increasing side, the opposite ratio of powers gives
a uniform integer lower bound. -/
theorem increasing_gap (pp : 0 < p) (hi : 2^p < 3^u) :
    2^p + 16*p^15*2^p ≤ 16*p^15*3^u := by
  have h : (2:ℝ)^p < 3^u := by exact_mod_cast hi
  have e : -LogTwoThree.diff p u = Real.log ((3:ℝ)^u/2^p) := by
    rw [Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    unfold LogTwoThree.diff
    ring
  have one : 1 ≤ (3:ℝ)^u/2^p := (one_le_div (by positivity)).mpr h.le
  have g : |LogTwoThree.diff p u| * (2:ℝ)^p ≤ 3^u-2^p := by
    rw [← abs_neg,e,abs_of_nonneg (Real.log_nonneg one)]
    have a := mul_le_mul_of_nonneg_right
      (Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < 3^u/2^p))
      (by positivity : (0:ℝ) ≤ 2^p)
    rwa [sub_mul,div_mul_cancel₀ _ (by positivity),one_mul] at a
  have b := mul_le_mul_of_nonneg_right (LogTwoThree.uniform_bound pp u)
    (by positivity : (0:ℝ) ≤ 2^p)
  rw [one_mul,mul_assoc] at b
  have c := b.trans (mul_le_mul_of_nonneg_left g (by positivity))
  rw [mul_sub,le_sub_iff_add_le] at c
  exact_mod_cast c

theorem increasing_separated (px : 0 < x) (pp : 0 < p) (len : t+r=p)
    (hi : 2^p < 3^oddSteps t x) :
    32*p^15*(2^r*x) + 2^r*x < 32*p^15*orbit shortcut t x := by
  have a := Nat.mul_le_mul_right x (increasing_gap pp hi)
  have b : 3^oddSteps t x*x ≤ 2^t*orbit shortcut t x := by
    rw [evaluate]
    exact Nat.le_add_right _ _
  have c := Nat.mul_le_mul_left (16*p^15) b
  have pos : 0 < 2^p*x := by positivity
  have z : 32*p^15*(2^p*x)+2^p*x < 32*p^15*(2^t*orbit shortcut t x) := by
    nlinarith only [a,c,pos]
  apply Nat.lt_of_mul_lt_mul_left (a := 2^t)
  rw [← len,pow_add] at z
  rw [← len]
  nlinarith only [z]

end ConjectureLab.Collatz.Sparse

/-!
## Closure with a finite number of bits of slack

Allow 2^r times the start to be at most 2^q times the endpoint.
The original argument for a binary deletion suffix then works with
q extra bits at the cut. One extra bit suffices for separation.
-/

namespace ConjectureLab.Collatz.Sparse

variable {x p u t r l k d W m i j s q : ℕ}

theorem GroupBound.slack_closed (f : GroupBound l (2*d) W) (pd : 0 < d)
    (px : 0 < x) (le : s ≤ t) (low : orbit shortcut s x ≤ 2^m)
    (close : 2^r*x ≤ 2^q*orbit shortcut t x)
    (e : Blocks l k x t) (av : ¬Short l x t) :
    (t+r)^d ≤ 2^(k+3) * (18*(m+q+W))^d := by
  obtain ⟨i,j,ij,a,b⟩ := e.cut le
  have top : 2^r*x ≤ 2^(t-s+(m+q)) := by
    refine close.trans ?_
    rw [← Nat.add_sub_of_le le,shortcut_orbit_add,Nat.add_sub_of_le le]
    have h := (increase (orbit shortcut s x) (t-s)).trans (Nat.mul_le_mul_left _ low)
    refine (Nat.mul_le_mul_left (2^q) h).trans_eq ?_
    rw [pow_add,pow_add]
    ring
  have bound := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.le_mul_of_pos_right _ px).trans top)
  have size := (Nat.le_mul_of_pos_left x (Nat.two_pow_pos r)).trans top
  have no₂ : ¬Short l (orbit shortcut s x) (t-s) := by
    intro h
    have h' := h.prepend
    rw [Nat.add_sub_of_le le] at h'
    exact av h'
  have first := f.power_plus pd (shortcut_positive px s)
    (low.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right m q))) b no₂
  have second := f.power_plus pd px size a (fun z => av (z.extend le))
  have z : t+r ≤ 2*(s+(t-s+(m+q)+W)) := by omega
  rw [add_assoc (t-s) (m+q) W, mul_pow 3] at second
  calc
    _ ≤ (2*(s+(t-s+(m+q)+W)))^d := Nat.pow_le_pow_left z d
    _ = 2^d*(s+(t-s+(m+q+W)))^d := by rw [mul_pow,add_assoc (t-s)]
    _ ≤ 2^d*(2^i*(3^d*(2^j*(3*(m+q+W))^d))) :=
      Nat.mul_le_mul_left _ (second.trans
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ first)))
    _ = 2^(i+j)*(18*(m+q+W))^d := by
      rw [pow_add,mul_pow 3,mul_pow 18,show 18=2*3*3 by rfl,mul_pow,mul_pow]
      ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ij)

def slackConstant (W q d : ℕ) := 8*((18*(20+(q+W)))^2*4)^d

theorem GroupBound.slack_polynomial (f : GroupBound l (2*(2*d)) W) (pd : 0 < d)
    (px : 0 < x) (pp : 0 < p) (len : t+r=p) (le : s ≤ t)
    (low : orbit shortcut s x ≤ 16*p^16) (close : 2^r*x ≤ 2^q*orbit shortcut t x)
    (e : Blocks l k x t) (av : ¬Short l x t) :
    p^d ≤ slackConstant W q d * 2^k := by
  have h := f.slack_closed (by positivity) px le (low.trans (small_bits p)) close e av
  rw [len,show 2*d=d+d by omega,pow_add,← two_mul d,add_assoc _ q W] at h
  have a := Nat.pow_le_pow_left (square_bits pp (q+W)) d
  rw [← pow_mul,mul_pow _ p] at a
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.pow_pos (n:=d) pp)
  exact (h.trans (Nat.mul_le_mul_left _ a)).trans_eq (by
    unfold slackConstant
    rw [pow_add]
    ring)

theorem GroupBound.almost_closed (f : GroupBound l (2*(2*d)) W) (pd : 0 < d)
    (px : 0 < x) (pp : 0 < p) (len : t+r=p)
    (lo : 3^oddSteps t x < 2^p)
    (near : 32*p^15*(2^r*x) ≤ 32*p^15*orbit shortcut t x + 2^r*x)
    (e : Blocks l k x t) (av : ¬Short l x t) :
    p^d ≤ slackConstant W 1 d * 2^k := by
  obtain ⟨i,lt,h⟩ := small_of_close px pp len lo near
  have close : 2^r*x ≤ 2^1*orbit shortcut t x := by
    have one : 1 ≤ p^15 := Nat.pow_pos pp
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 16*p^15 by positivity)
    nlinarith only [near, Nat.mul_le_mul_right (2^r*x) one,
      Nat.zero_le (p^15*(2^r*x))]
  exact f.slack_polynomial pd px pp len lt.le h.le close e av

theorem GroupBound.separation (f : GroupBound l (2*(2*d)) W) (pd : 0 < d)
    (px : 0 < x) (pp : 0 < p) (len : t+r=p)
    (e : Blocks l k x t) (av : ¬Short l x t)
    (few : slackConstant W 1 d * 2^k < p^d) :
    Separated p r x (orbit shortcut t x) (oddSteps t x) := by
  rcases lt_or_gt_of_ne (Markers.powers_ne pp (oddSteps t x)) with lo|hi
  · exact .inl ⟨lo,lt_of_not_ge (fun a =>
      few.not_ge (f.almost_closed pd px pp len lo a e av))⟩
  exact .inr ⟨hi,increasing_separated px pp len hi⟩

/-- A qualitative statement from the rational subspace theorem.
The preceding version displays the constant from any group bound. -/
theorem RationalCase.separation (S : RationalCase) (l d : ℕ) (pd : 0 < d) :
    ∃ C : ℕ, ∀ x p k t r, 0 < x → 0 < p → t+r=p →
      Blocks l k x t → ¬Short l x t → C*2^k < p^d →
      Separated p r x (orbit shortcut t x) (oddSteps t x) := by
  obtain ⟨W,f⟩ := S.groups l (2*(2*d))
  exact ⟨slackConstant W 1 d,fun _ _ _ _ _ px pp len e av few =>
    f.separation pd px pp len e av few⟩

end ConjectureLab.Collatz.Sparse

/-!
## Removing the short-return condition

The endpoint following a short return is itself periodic. This
bounds the endpoint in terms of the pattern length. On large inputs
we keep the sign conclusion, and a sufficiently close endpoint at a
long time forces a short period at the initial input itself.
-/

namespace ConjectureLab.Collatz.Sparse

variable {x y t r l p k q d W : ℕ}

theorem Short.tail_period (h : Short l x t) :
    ∃ q, 0 < q ∧ q ≤ l ∧ orbit shortcut q (orbit shortcut t x) = orbit shortcut t x := by
  obtain ⟨i,q,pq,ql,le,b⟩ := h
  refine ⟨q,pq,ql,?_⟩
  rw [← shortcut_orbit_add, show t+q=i+q+(t-i) by omega,
      shortcut_orbit_add,b,← shortcut_orbit_add,Nat.add_sub_of_le (by omega : i ≤ t)]

theorem Short.endpoint_bound (h : Short l x t) (px : 0 < x) :
    orbit shortcut t x ≤ 3^l := by
  obtain ⟨q,pq,ql,back⟩ := h.tail_period
  let y := orbit shortcut t x
  have py : 0 < y := shortcut_positive px t
  have e := evaluate y q
  change orbit shortcut q y = y at back
  rw [back] at e
  have lo : 3^oddSteps q y < 2^q := by
    rcases lt_or_gt_of_ne (Markers.powers_ne pq (oddSteps q y)) with lt|gt
    · exact lt
    have bad := Nat.mul_lt_mul_of_pos_right gt py
    omega
  have b := Nat.mul_le_mul_right y (Nat.succ_le_of_lt lo)
  have a : y ≤ intercept y q := by nlinarith only [b,e]
  exact (a.trans (intercept_le y q)).trans (Nat.pow_le_pow_right (by decide) ql)

theorem Short.separated (h : Short l x t) (large : 2*3^l < x)
    (pp : 0 < p) (len : t+r=p) :
    Separated p r x (orbit shortcut t x) (oddSteps t x) := by
  have px : 0 < x := by omega
  have y := h.endpoint_bound px
  have far : 2*orbit shortcut t x < 2^r*x :=
    ((Nat.mul_le_mul_left 2 y).trans_lt large).trans_le
      (Nat.le_mul_of_pos_left x (Nat.two_pow_pos r))
  have a : 3^oddSteps t x*x ≤ 2^t*orbit shortcut t x := by
    rw [evaluate]
    exact Nat.le_add_right _ _
  have lo : 3^oddSteps t x < 2^p := by
    apply Nat.lt_of_mul_lt_mul_right (a := x)
    rw [← len,pow_add,mul_assoc]
    exact a.trans_lt (Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos t))
  refine Or.inl ⟨lo,?_⟩
  have g : 0 < p^15 := Nat.pow_pos pp
  nlinarith only [Nat.mul_lt_mul_of_pos_left far g,
    Nat.le_mul_of_pos_left (2^r*x) g, Nat.zero_le (2^r*x)]

theorem GroupBound.large_separation (f : GroupBound l (2*(2*d)) W) (pd : 0 < d)
    (large : 2*3^l < x) (pp : 0 < p) (len : t+r=p)
    (e : Blocks l k x t) (few : slackConstant W 1 d * 2^k < p^d) :
    Separated p r x (orbit shortcut t x) (oddSteps t x) := by
  by_cases h : Short l x t
  · exact h.separated large pp len
  exact f.separation pd (by omega) pp len e h few

/-- Relative distance at most 1/(32*p^15) from a dyadic multiple. -/
def DyadicNear (p r x y : ℕ) : Prop :=
  32*p^15*(2^r*x) ≤ 32*p^15*y + 2^r*x ∧
  32*p^15*y ≤ 32*p^15*(2^r*x) + 2^r*x

theorem GroupBound.near_period (f : GroupBound l (2*(2*d)) W) (pd : 0 < d)
    (px : 0 < x) (pp : 0 < p) (len : t+r=p)
    (e : Blocks l k x t) (few : slackConstant W 1 d * 2^k < p^d)
    (long : 2*3^l < 32*p^15) (near : DyadicNear p r x (orbit shortcut t x)) :
    orbit shortcut t x = 2^r*x ∧ ∃ q, 0 < q ∧ q ≤ l ∧ orbit shortcut q x = x := by
  have h : Short l x t := by
    by_contra av
    rcases f.separation pd px pp len e av few with b|b
    · exact b.2.not_ge near.1
    exact b.2.not_ge near.2
  have one : 1 ≤ p^15 := Nat.pow_pos pp
  have close : 2^r*x ≤ 2*orbit shortcut t x := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 16*p^15 by positivity)
    nlinarith only [near.1, Nat.mul_le_mul_right (2^r*x) one,
      Nat.zero_le (p^15*(2^r*x))]
  have small := (close.trans (Nat.mul_le_mul_left 2 (h.endpoint_bound px))).trans_lt long
  have eq : orbit shortcut t x = 2^r*x := by
    rcases lt_trichotomy (orbit shortcut t x) (2^r*x) with lt|eq|gt
    · nlinarith only [near.1,small,Nat.mul_le_mul_left (32*p^15) (Nat.succ_le_of_lt lt)]
    · exact eq
    nlinarith only [near.2,small,Nat.mul_le_mul_left (32*p^15) (Nat.succ_le_of_lt gt)]
  obtain ⟨q,pq,ql,back⟩ := h.tail_period
  rw [eq] at back
  refine ⟨eq,q,pq,ql,?_⟩
  rw [← orbit_shortcut_prepend_twos r q x, add_comm r q, shortcut_orbit_add,back]
  exact orbit_shortcut_prepend_twos r 0 x

/-- Even a transient leading to a short cycle cannot account for
relative closeness in the sparse regime. -/
theorem RationalCase.near_period (S : RationalCase) (l d : ℕ) (pd : 0 < d) :
    ∃ C : ℕ, ∀ x p k t r, 0 < x → 0 < p → t+r=p →
      Blocks l k x t → C*2^k < p^d → DyadicNear p r x (orbit shortcut t x) →
      orbit shortcut t x = 2^r*x ∧ ∃ q, 0 < q ∧ q ≤ l ∧ orbit shortcut q x = x := by
  obtain ⟨W,f⟩ := S.groups l (2*(2*d))
  refine ⟨max (slackConstant W 1 d) ((2*3^l)^d),?_⟩
  intro x p k t r px pp len e few near
  have a := (Nat.mul_le_mul_right (2^k) (le_max_left _ _)).trans_lt few
  have b := ((le_max_right _ _).trans
    (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos k))).trans_lt few
  have c : 2*3^l < p := by
    by_contra! h
    exact b.not_ge (Nat.pow_le_pow_left h d)
  have g : 2*3^l < 32*p^15 := c.trans_le ((Nat.le_pow (by decide : 0 < 15)).trans
    (Nat.le_mul_of_pos_left _ (by decide)))
  exact f.near_period pd px pp len e a g near

end ConjectureLab.Collatz.Sparse
