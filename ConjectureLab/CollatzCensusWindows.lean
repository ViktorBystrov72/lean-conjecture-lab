module

public import ConjectureLab.CollatzWindowScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Translated period windows with a symbolic logarithmic input

The gap estimate and the interval-compression rate can be changed
independently. The parameters are natural numbers so the final
bound uses only integer powers. The factor in front of the bound
is uniform in the translate and in both clock coefficients.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Periods.Census
noncomputable section
open Finset Packing Intervals

/-- A uniform lower bound on the two-logarithm form. It corresponds
to exponent 1 + m/n for approximation of a logarithm ratio. -/
def Form (m n : ℕ) (C : ℝ) : Prop :=
  ∀ P U : ℕ, 0 < P → 1 ≤ C*(P:ℝ)^m*|LogTwoThree.diff P U|^n

variable {Q C : ℝ} {m n w d v a b H A : ℕ}
  {ι : Type*} {s : Finset ι} {p u : ι → ℕ}

private theorem choose_cut (one : 1 ≤ Q) (vp : 0 < v)
    (rate_le : rate^v ≤ (2:ℝ)^d) :
    ∃ j : ℕ, rate^j ≤ Q^d ∧ 1/(2:ℝ)^j ≤ 2/Q^v := by
  have qp : 0 < Q := by linarith only [one]
  obtain ⟨j,l,h⟩ := exists_nat_pow_near (one_le_pow₀ (n:=v) one)
    (by norm_num : (1:ℝ) < 2)
  have r := rate_pos
  refine ⟨j,?_,?_⟩
  · apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) vp.ne').mp
    calc
      (rate^j)^v = (rate^v)^j := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
      _ ≤ ((2:ℝ)^d)^j := pow_le_pow_left₀ (by positivity) rate_le j
      _ = ((2:ℝ)^j)^d := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
      _ ≤ (Q^v)^d := pow_le_pow_left₀ (by positivity) l d
      _ = (Q^d)^v := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  rw [pow_succ'] at h
  exact h.le

private theorem product_exclusion {P E : ℝ}
    (one : 1 ≤ Q) (cp : 1 ≤ C) (np : 0 < n) (pp : 0 ≤ P) (ep : 0 ≤ E)
    (ex : w*m ≤ d*m+(d+v)*n) (first : Q^d*P ≤ Q^w)
    (last : Q^(d+v)*(C*E) < 1) (low : 1 ≤ C*P^m*E^n) : False := by
  have qp : 0 < Q := by linarith only [one]
  have pos : 0 < C := by linarith only [cp]
  have c : C ≤ C^n := by
    simpa only [pow_one] using pow_le_pow_right₀ cp (show 1 ≤ n from np)
  have l : 1 ≤ C^n*P^m*E^n := low.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c (by positivity)) (by positivity))
  have h := pow_lt_pow_left₀ last (by positivity) np.ne'
  rw [one_pow] at h
  have bad : (Q^w)^m < (Q^w)^m := by
    calc
      _ = Q^(w*m) := (pow_mul ..).symm
      _ ≤ Q^(d*m+(d+v)*n) := pow_le_pow_right₀ one ex
      _ ≤ Q^(d*m+(d+v)*n)*(C^n*P^m*E^n) := le_mul_of_one_le_right (by positivity) l
      _ = (Q^d*P)^m*(Q^(d+v)*(C*E))^n := by
        rw [pow_add,pow_mul,pow_mul,mul_pow,mul_pow,mul_pow]
        ring
      _ ≤ (Q^w)^m*(Q^(d+v)*(C*E))^n :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) first m) (by positivity)
      _ < _ := mul_lt_of_lt_one_right (by positivity) h
  exact (lt_irrefl _ bad)

private theorem small_strip (one : 1 ≤ Q) (cp : 1 ≤ C) (np : 0 < n)
    (area : w ≤ d+v) (ex : w*m ≤ d*m+(d+v)*n) (low : Form m n C)
    (coeff : 0 < a+b) (inj : Set.InjOn (clock a b p u) ↑s)
    (box : Span s (clock a b p u) (Q^w))
    (thin : Span s (fun i => gap (p i) (u i)) (2/Q^v)) :
    (s.card:ℝ) ≤ (32+2*C)*Q^d := by
  have qp : 0 < Q := by linarith only [one]
  have pos : 0 < C := by linarith only [cp]
  have q := one_le_pow₀ (n:=d) one
  by_contra! bad
  have many : 1 < s.card := by
    exact_mod_cast (show (1:ℝ) < s.card by nlinarith only [bad,cp,q])
  have dense : 16*Q^w*(2/Q^v) < s.card := by
    have f : Q^w ≤ Q^d*Q^v := by rw [← pow_add]; exact pow_le_pow_right₀ one area
    calc
      _ ≤ 16*(Q^d*Q^v)*(2/Q^v) := by gcongr
      _ = 32*Q^d := by field_simp; ring
      _ < _ := by linarith only [bad,show 0 < C*Q^d by positivity]
  obtain ⟨P,U,pp,first,last⟩ := small_form coeff inj (by positivity) (by positivity)
    many dense box thin
  have d₁ : 2*C*Q^d < (s.card:ℝ)-1 := by linarith only [bad,q]
  have d₂ : 2*Q^d ≤ (s.card:ℝ)-1 := by
    linarith only [d₁,mul_le_mul_of_nonneg_right cp (show 0 ≤ Q^d by positivity)]
  have h : Q^d*P ≤ Q^w := by
    linarith only [first,mul_le_mul_of_nonneg_right d₂ (show 0 ≤ (P:ℝ) by positivity)]
  have f : 0 < |LogTwoThree.diff P U| := by
    have e := low P U pp
    by_contra! r
    rw [le_antisymm r (abs_nonneg _),zero_pow np.ne',mul_zero] at e
    exact (by norm_num at e)
  have l : Q^(d+v)*(C*|LogTwoThree.diff P U|) < 1 := by
    have e := (mul_lt_mul_of_pos_right d₁ f).trans_le last
    rw [lt_div_iff₀ (by positivity)] at e
    rw [pow_add]
    linarith only [e]
  exact product_exclusion one cp np (by positivity) (abs_nonneg _) ex h l (low P U pp)


/-- Every finite set of distinct readings in a translated window
satisfies the power bound. C is independent of the window and clock. -/
theorem windows (cp : 1 ≤ C) (np : 0 < n) (dp : 0 < d) (vp : 0 < v) (wp : 0 < w)
    (rate_le : rate^v ≤ (2:ℝ)^d) (area : w ≤ d+v)
    (ex : w*m ≤ d*m+(d+v)*n) (low : Form m n C)
    (coeff : 0 < a+b) (S : Finset ℕ)
    (hits : ∀ i ∈ S, A ≤ i ∧ i < A+H ∧ Reading a b i) :
    (S.card:ℝ)^w ≤ ((203+2*C)^w)*(H:ℝ)^d := by
  rcases Nat.eq_zero_or_pos H with rfl|hp
  · have e : S = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi => by
      obtain ⟨l,h,_⟩ := hits i hi
      omega
    simp [e,zero_pow wp.ne',zero_pow dp.ne']
  obtain ⟨Q,one,eq⟩ := window_root hp wp
  have qp : 0 < Q := by linarith only [one]
  obtain ⟨j,r,cut⟩ := choose_cut one vp rate_le
  obtain ⟨x,P,U,sample,f⟩ := samples_exist (fun i hi => (hits i hi).2.2)
  obtain ⟨V,sub,cnt,gaps⟩ := sample.split j
  have box : Span V (clock a b P U) (Q^w) := by
    intro i hi k hk
    have e (x : ℕ) (hx : x ∈ V) : clock a b P U x = x := by
      unfold clock
      rw [← f x (sub hx)]
    rw [e i hi,e k hk,eq,abs_le]
    obtain ⟨l,h,_⟩ := hits i (sub hi)
    obtain ⟨l',h',_⟩ := hits k (sub hk)
    have f₁ : (i:ℝ) ≤ (k:ℝ)+H := by exact_mod_cast (by omega : i ≤ k+H)
    have f₂ : (k:ℝ) ≤ (i:ℝ)+H := by exact_mod_cast (by omega : k ≤ i+H)
    constructor <;> linarith only [f₁,f₂]
  have thin : Span V (fun i => gap (P i) (U i)) (2/Q^v) := by
    intro i hi k hk
    obtain ⟨l,h⟩ := gaps i hi
    obtain ⟨l',h'⟩ := gaps k hk
    rw [abs_le]
    constructor <;> linarith only [l,h,l',h',cut]
  have e := small_strip one cp np area ex low coeff (sample.unique.mono sub) box thin
  have y : (S.card:ℝ) ≤ (203+2*C)*Q^d := by linarith only [cnt,r,e]
  have t := pow_le_pow_left₀ (by positivity) y w
  rwa [mul_pow,← pow_mul,Nat.mul_comm d w,pow_mul,eq] at t

end
end ConjectureLab.Collatz.Periods.Census
