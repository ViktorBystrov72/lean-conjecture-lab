module

public import ConjectureLab.CollatzSparseHeightApplications
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Lower bounds in terms of the actual length

The controlled quantity is usually log₂(1 + p/w), where w is constant
or grows at most linearly in log₂ p. We give a single explicit threshold
for every coefficient strictly below 1/(8 log₂(7/4)). One additional
piece is allowed so that the conclusion applies directly to error counts.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid

open HeightIncrements Filter PeriodicJumps

noncomputable section

variable {C ε w c z U : ℝ} {k n j p l x t r u y : ℕ}

theorem bits_div {a b : ℝ} (pa : 0 < a) (pb : 0 < b) :
    bits (a/b) = bits a - bits b := by
  rw [bits,Real.log_div pa.ne' pb.ne',sub_div]
  rfl

theorem binary_log_square (v : ℝ) (one : 1 ≤ v) : (bits v)^2 ≤ 4*v := by
  obtain ⟨n,_,lo,hi⟩ := dyadic_index (show (2:ℝ)^0 ≤ v by rwa [pow_zero])
  have l := (dyadic_bits lo hi).2
  have a := square_log (2^n) (Nat.two_pow_pos _)
  rw [Nat.log_pow (by decide)] at a
  have b : ((n:ℝ)+1)^2 ≤ 4*2^n := by exact_mod_cast a
  exact (pow_le_pow_left₀ (bits_nonneg one) l 2).trans
    (b.trans (mul_le_mul_of_nonneg_left lo (by norm_num)))

theorem small_denominator (ep : 0 < ε) (w1 : 1 ≤ w)
    (cap : w ≤ C*z) (fee : 4*C ≤ ε^2*z) (zp : 0 ≤ z) :
    bits w ≤ ε*z := by
  have a := mul_le_mul_of_nonneg_right fee zp
  have b : 0 ≤ ε*z := by positivity
  nlinarith only [binary_log_square w w1,cap,a,b,sq_nonneg (bits w-ε*z)]

def lengthExponent (C ε : ℝ) : ℕ := 2^(minExponent ε+1) + ⌈4*C/ε^2⌉₊

theorem length_lower (ep : 0 < ε) (le : 2^lengthExponent C ε ≤ p) :
    2^(minExponent ε+1) ≤ bits p ∧ 4*C ≤ ε^2*bits p := by
  have a := bits_mono (by positivity)
    (show (2:ℝ)^lengthExponent C ε ≤ p by exact_mod_cast le)
  rw [bits_two,lengthExponent,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat] at a
  have lo : (2:ℝ)^(minExponent ε+1) ≤ bits p :=
    (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans a
  have hi := (Nat.le_ceil (4*C/ε^2)).trans ((le_add_of_nonneg_left
    (by positivity : (0:ℝ) ≤ 2^(minExponent ε+1))).trans a)
  exact ⟨lo,by rw [mul_comm (ε^2)]; exact (div_le_iff₀ (by positivity)).mp hi⟩

theorem large_bits (ep : 0 < ε) (el : ε ≤ 1/2)
    (hi : (2:ℝ)^(minExponent ε+1) ≤ z) :
    2 ≤ z ∧ 1 ≤ bits z ∧ 8 ≤ ε*z ∧ 8 ≤ ε*bits z := by
  have a := minExponent_spec ep
  have b : (8:ℝ) ≤ ε*minExponent ε := by
    have u : ε^2 ≤ ε := by nlinarith only [el,ep]
    linarith only [a,mul_le_mul_of_nonneg_right u (Nat.cast_nonneg (α:=ℝ) (minExponent ε))]
  have z1 : (2:ℝ) ≤ z := le_trans
    (by rw [pow_succ]; exact le_mul_of_one_le_left (by norm_num) (one_le_pow₀ (by norm_num))) hi
  have h := bits_mono (by positivity) hi
  rw [bits_two,Nat.cast_succ] at h
  have q : (minExponent ε:ℝ) ≤ z := by
    apply le_trans _ hi
    exact_mod_cast (show minExponent ε ≤ 2^(minExponent ε+1) by
      exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  exact ⟨z1,by linarith only [h,Nat.cast_nonneg (α:=ℝ) (minExponent ε)],
    b.trans (mul_le_mul_of_nonneg_left q ep.le),
    b.trans (mul_le_mul_of_nonneg_left (by linarith only [h]) ep.le)⟩

theorem normalized_lower (ep : 0 < ε) (el : ε ≤ 1/2)
    (le : 2^lengthExponent C ε ≤ p) (w1 : 1 ≤ w) (cap : w ≤ C*bits p) :
    (1-ε)*bits p ≤ bits (1 + (p:ℝ)/w) ∧
      (2:ℝ)^minExponent ε ≤ bits (1 + (p:ℝ)/w) := by
  obtain ⟨a,b⟩ := length_lower ep le
  have pp : 0 < p := (Nat.two_pow_pos _).trans_le le
  have wp : 0 < w := zero_lt_one.trans_le w1
  have zp : 0 ≤ bits p := le_trans (by positivity) a
  have d := small_denominator ep w1 cap b zp
  have m := bits_mono (by positivity : (0:ℝ) < (p:ℝ)/w)
    (le_add_of_nonneg_left (show (0:ℝ) ≤ 1 by norm_num))
  rw [bits_div (by positivity) wp] at m
  have low : (1-ε)*bits p ≤ bits (1 + (p:ℝ)/w) := by linarith only [d,m]
  rw [pow_succ] at a
  exact ⟨low,le_trans (by linarith only [a,mul_le_mul_of_nonneg_right el zp]) low⟩

/-- Loss from normalization and conversion to the second logarithm. -/
theorem Estimate.length_rate (e : Estimate k (bits (1 + (p:ℝ)/w)))
    (ep : 0 < ε) (el : ε ≤ 1/2) (le : 2^lengthExponent C ε ≤ p)
    (w1 : 1 ≤ w) (cap : w ≤ C*bits p) :
    (1-ε)^3*bits p*bits (bits p) ≤ 8*slope*k := by
  let U := bits (1 + (p:ℝ)/w)
  obtain ⟨a,_⟩ := length_lower ep le
  obtain ⟨z1,h1,_,pay⟩ := large_bits ep el a
  obtain ⟨low,g⟩ := normalized_lower ep el le w1 cap
  have up : 0 < U := lt_of_lt_of_le (by positivity) g
  have zp : 0 < bits p := by linarith only [z1]
  have hp : 0 ≤ bits (bits p) := zero_le_one.trans h1
  have d : 0 ≤ 1-ε := by linarith only [el]
  have half : bits p / 2 ≤ U :=
    le_trans (by linarith only [mul_le_mul_of_nonneg_right el zp.le]) low
  have h := bits_mono (by positivity) half
  have two : bits 2 = 1 := by simpa using bits_two 1
  rw [bits_div zp (by positivity),two] at h
  have extra : (1-ε)*bits (bits p) ≤ bits U := by linarith only [h,pay]
  have t := mul_le_mul low extra (mul_nonneg d hp) up.le
  calc
    _ = (1-ε)*(((1-ε)*bits p)*((1-ε)*bits (bits p))) := by ring
    _ ≤ (1-ε)*(U*bits U) := mul_le_mul_of_nonneg_left t d
    _ = (1-ε)*bits U*U := by ring
    _ ≤ _ := e.leading_at up.le ep g (le_max_right _ _)

def tolerance (c : ℝ) := min (1/2) ((1-8*slope*c)/4)

def lengthThreshold (C c : ℝ) := 2^lengthExponent C (tolerance c)

theorem tolerance_spec (hc : c < 1/(8*slope)) :
    0 < tolerance c ∧ tolerance c ≤ 1/2 ∧
      8*slope*c + tolerance c ≤ (1-tolerance c)^3 := by
  have s := slope_pos
  have a := (lt_div_iff₀ (by positivity : 0 < 8*slope)).mp hc
  have e : 0 < tolerance c := lt_min (by norm_num) (by linarith only [a])
  have l : tolerance c ≤ 1/2 := min_le_left _ _
  have q : tolerance c ≤ (1-8*slope*c)/4 := min_le_right _ _
  have v := mul_nonneg (sq_nonneg (tolerance c))
    (show 0 ≤ 3-tolerance c by linarith only [l])
  exact ⟨e,l,by linarith only [q,v]⟩

theorem Estimate.actual (e : Estimate k (bits (1 + (p:ℝ)/w)))
    (hc : c < 1/(8*slope)) (le : lengthThreshold C c ≤ p)
    (w1 : 1 ≤ w) (cap : w ≤ C*bits p) (count : k ≤ j+1) :
    c*bits p*bits (bits p) ≤ j := by
  obtain ⟨ep,el,vc⟩ := tolerance_spec hc
  unfold lengthThreshold at le
  have base := e.length_rate ep el le w1 cap
  obtain ⟨a,_⟩ := length_lower ep le
  obtain ⟨z1,h1,pay,_⟩ := large_bits ep el a
  have h := mul_le_mul_of_nonneg_right pay (show 0 ≤ bits (bits p) by linarith only [h1])
  have ne : 0 ≤ bits p * bits (bits p) := mul_nonneg
    (by linarith only [z1]) (zero_le_one.trans h1)
  have lead := mul_le_mul_of_nonneg_right vc ne
  have cost : (k:ℝ) ≤ j+1 := by exact_mod_cast count
  have sp := slope_pos
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 8*slope)
  linarith only [base,lead,h,h1,slope_lt,mul_le_mul_of_nonneg_left cost sp.le]

theorem Estimate.return_growth (e : Estimate k (returnBits l p))
    (hc : c < 1/(8*slope)) (le : lengthThreshold ((l:ℝ)+21) c ≤ p)
    (count : k ≤ j+1) : c*bits p*bits (bits p) ≤ j := by
  have ep := (tolerance_spec hc).1
  obtain ⟨a,_⟩ := length_lower (C:=(l:ℝ)+21) ep le
  have z := (large_bits ep (tolerance_spec hc).2.1 a).1
  unfold returnBits at e
  apply e.actual hc le _ _ count
  · linarith only [z,Nat.cast_nonneg (α:=ℝ) l]
  linarith only [mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α:=ℝ) l),
    z,Nat.cast_nonneg (α:=ℝ) l]

theorem Estimate.forward_growth (e : Estimate k (forwardBits l x t))
    (pl : 0 < l) (hc : c < 1/(8*slope)) (le : lengthThreshold (h x + l) c ≤ t)
    (count : k ≤ j+1) : c*bits t*bits (bits t) ≤ j := by
  have ep := (tolerance_spec hc).1
  obtain ⟨a,_⟩ := length_lower (C:=h x + l) ep le
  have z := (large_bits ep (tolerance_spec hc).2.1 a).1
  have h1 : (1:ℝ) ≤ l := by exact_mod_cast pl
  have hn : 1 ≤ h x + l := h1.trans (le_add_of_nonneg_left (h_nonneg _))
  unfold forwardBits at e
  exact e.actual hc le hn
    (le_mul_of_one_le_right (zero_le_one.trans hn) (by linarith only [z])) count

theorem EvertseFerretti.cycle_growth (ef : EvertseFerretti) (pl : 0 < l)
    (a : Periods.Lap x p) (lt : l < p) (e : Cover l k x p)
    (hc : c < 1/(8*slope)) (le : lengthThreshold ((l:ℝ)+21) c ≤ p) :
    c*bits p*bits (bits p) ≤ k :=
  (ef.cycle pl a lt e).return_growth hc le (Nat.le_succ _)

theorem EvertseFerretti.record_growth (ef : EvertseFerretti) (pl : 0 < l)
    (a : Markers.Return p u x t r y) (b : Markers.Record p u) (e : Cover l k x t)
    (hc : c < 1/(8*slope)) (le : lengthThreshold ((l:ℝ)+21) c ≤ p) :
    c*bits p*bits (bits p) ≤ k :=
  (ef.record pl a b e).return_growth hc le (Nat.le_succ _)

theorem EvertseFerretti.escape_growth (ef : EvertseFerretti) (pl : 0 < l)
    (px : 0 < x) (a : InjectiveOrbit x) (e : Cover l k x t)
    (hc : c < 1/(8*slope)) (le : lengthThreshold (h x + l) c ≤ t) :
    c*bits t*bits (bits t) ≤ k :=
  (ef.escape pl px a e).forward_growth pl hc le (Nat.le_succ _)

theorem EvertseFerretti.jump_growth (ef : EvertseFerretti) {d : ℕ} (e : Found l k x t d)
    (hc : c < 1/(8*slope)) (le : lengthThreshold (h x + (l+1:ℕ)) c ≤ t+d) :
    c*bits (t+d:ℕ)*bits (bits (t+d:ℕ)) ≤ k :=
  (ef.jump_clock e).2.forward_growth (Nat.succ_pos _) hc le (Nat.le_succ _)

variable {Q : Type} [Fintype Q]

theorem EvertseFerretti.cycle_error_growth (ef : EvertseFerretti)
    (P : Predictor Q) (q : Q) (hi : Fintype.card Q ≤ l) (a : Periods.Lap x p) (lt : l < p)
    (hc : c < 1/(8*slope)) (le : lengthThreshold ((↑(l+1:ℕ):ℝ)+21) c ≤ p) :
    c*bits p*bits (bits p) ≤ (P.errors q x p).card :=
  (ef.cycle_errors P q hi a lt).return_growth hc le le_rfl

theorem EvertseFerretti.record_error_growth (ef : EvertseFerretti)
    (P : Predictor Q) (q : Q) (hi : Fintype.card Q ≤ l)
    (a : Markers.Return p u x t r y) (b : Markers.Record p u)
    (hc : c < 1/(8*slope)) (le : lengthThreshold ((↑(l+1:ℕ):ℝ)+21) c ≤ p) :
    c*bits p*bits (bits p) ≤ (P.errors q x t).card :=
  (ef.record_errors P q hi a b).return_growth hc le le_rfl

theorem EvertseFerretti.escape_error_growth (ef : EvertseFerretti)
    (P : Predictor Q) (q : Q) (hi : Fintype.card Q ≤ l)
    (px : 0 < x) (a : InjectiveOrbit x)
    (hc : c < 1/(8*slope)) (le : lengthThreshold (h x + (l+1:ℕ)) c ≤ t) :
    c*bits t*bits (bits t) ≤ (P.errors q x t).card :=
  (ef.prediction P q hi px (injective_no_short a l t)).forward_growth
    (Nat.succ_pos _) hc le le_rfl

end
end ConjectureLab.Collatz.Sparse.HeightGrid
