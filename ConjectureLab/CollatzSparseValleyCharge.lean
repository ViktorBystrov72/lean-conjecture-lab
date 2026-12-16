module

public import ConjectureLab.CollatzSparsePositive
public import ConjectureLab.LogTwoThreeCertificate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# One logarithmic error per valley

A complete run of ones and the following run of zeros together
contribute at most log(1+1/x), where x is their input. This gives
bounds on a cycle minimum using the actual valley count and all
three versions of the certified two-logarithm estimate.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive

open LogTwoThree

noncomputable section

variable {x b a y z k t d p : ℕ}

theorem log_unit (pz : 0 < z) (le : z ≤ x) :
    (z:ℝ)*(Real.log ((x:ℝ)+1)-Real.log x) ≤ 1 := by
  have px : (0:ℝ) < x := by exact_mod_cast pz.trans_le le
  rw [← Real.log_div (by positivity) px.ne']
  have v := Real.log_le_sub_one_of_pos (show (0:ℝ) < (x+1:ℝ)/x by positivity)
  have cmp : (z:ℝ) ≤ x := by exact_mod_cast le
  have r : ((x:ℝ)+1)/x-1=1/x := by
    rw [add_div,div_self px.ne']
    ring
  rw [r] at v
  refine (mul_le_mul_of_nonneg_left v (Nat.cast_nonneg _)).trans ?_
  rw [← mul_div_assoc,mul_one]
  exact (div_le_one px).mpr cmp

theorem Piece.log_charge (f : Piece x b a) (pz : 0 < z) (le : z ≤ x) :
    (z:ℝ)*(diff (b+a) b + Real.log (orbit shortcut (b+a) x) - Real.log x) ≤ 1 := by
  have py := shortcut_positive (pz.trans_le le) (b+a)
  have h : (2:ℝ)^(b+a)*orbit shortcut (b+a) x ≤ 3^b*((x:ℝ)+1) := by
    exact_mod_cast (show 2^(b+a)*orbit shortcut (b+a) x ≤ 3^b*(x+1) by
      rw [← f.formula,pow_add,mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  have g := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow] at g
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) (log_unit pz le)
  unfold diff
  linarith only [g]

theorem Path.log_charge (f : Path k d x t) (pz : 0 < z)
    (low : ∀ i ≤ t, z ≤ orbit shortcut i x) :
    (z:ℝ)*(diff t (oddSteps t x) + Real.log (orbit shortcut t x) - Real.log x) ≤ k := by
  induction f with
  | nil => simp [orbit,oddSteps,diff]
  | @step k d x t b a front link w ih =>
    have h := ih (fun i hi => low i (by omega))
    have v := w.log_charge pz (low _ (by omega))
    rw [shortcut_orbit_add,oddSteps_add,w.odds]
    unfold diff at h v ⊢
    push_cast at v ⊢
    linarith only [h,v]

theorem Minimum.positive_diff (e : Minimum x p) :
    0 < diff p (oddSteps p x) := by
  have a : 3^oddSteps p x*x ≤ 2^p*x := by
    simpa only [e.loop] using (show 3^oddSteps p x*x ≤ 2^p*orbit shortcut p x by
      rw [evaluate]
      exact Nat.le_add_right _ _)
  have r := Nat.le_of_mul_le_mul_right a e.pos
  have h : (3:ℝ)^oddSteps p x < 2^p := by
    exact_mod_cast (lt_of_le_of_ne r (Markers.powers_ne e.long (oddSteps p x)))
  have u := Real.log_lt_log (by positivity) h
  rw [Real.log_pow,Real.log_pow] at u
  exact sub_pos.mpr u

theorem Minimum.log_charge (e : Minimum x p) (few : ABC.valleys p x ≤ k) :
    (x:ℝ)*|diff p (oddSteps p x)| ≤ k := by
  obtain ⟨d,path⟩ := Path.of_word x p
  have v := path.log_charge e.pos e.least
  rw [e.loop,add_sub_cancel_right,e.pairs] at v
  rw [abs_of_pos e.positive_diff]
  exact v.trans (by exact_mod_cast few)

theorem Minimum.lower_transfer (e : Minimum x p) (few : ABC.valleys p x ≤ k)
    {M j : ℕ} (lower : 1 ≤ (M:ℝ)*|diff p (oddSteps p x)|^j) :
    x^j ≤ k^j*M := by
  have h := pow_le_pow_left₀ (by positivity) (e.log_charge few) j
  rw [mul_pow] at h
  have c := mul_le_mul_of_nonneg_left lower (by positivity : (0:ℝ) ≤ (x:ℝ)^j)
  rw [mul_one] at c
  apply Nat.cast_le (α:=ℝ) |>.mp
  push_cast
  exact c.trans (by linarith only
    [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) M)])

theorem Minimum.linear15 (e : Minimum x p) (few : ABC.valleys p x ≤ k) :
    x ≤ k*(16*p^15) := by
  simpa only [pow_one] using e.lower_transfer few (j:=1) (M:=16*p^15) (by
    push_cast
    simpa only [pow_one] using uniform_bound e.long (oddSteps p x))

theorem Minimum.linear14 (e : Minimum x p) (few : ABC.valleys p x ≤ k) :
    x ≤ k*(2^83*p)^14 := by
  simpa only [pow_one] using e.lower_transfer few (j:=1) (M:=(2^83*p)^14) (by
    simp only [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat]
    simpa only [pow_one] using improved e.long (oddSteps p x))

theorem Minimum.quadratic (e : Minimum x p) (few : ABC.valleys p x ≤ k)
    (short : p < 2^2049) : x^2 ≤ k^2*(256*p^3) := by
  apply e.lower_transfer few
  push_cast
  exact finite_bound e.long short (oddSteps p x)

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive
