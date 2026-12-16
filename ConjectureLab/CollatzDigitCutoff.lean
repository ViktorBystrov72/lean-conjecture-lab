module

public import ConjectureLab.CollatzDigitOffset
public import ConjectureLab.CollatzDigitUniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two input cutoffs, one law of clock residues

The allowance for comparing means has an extra term proportional to
the logarithm of the cutoff ratio. It will disappear on multiplying
by the smaller cutoff and comparing with the larger one.
-/

@[expose] public section
namespace ConjectureLab.Collatz.ClockLaw
open Finset Real LogTwoThree
noncomputable section

variable {X Y n H h m : ℕ} {L : Test}

theorem move (A : Test) (x : 2^h ≤ X) (y : 2^h ≤ Y) (p q : ℕ) :
    |freq (shift A p q) X - freq A Y| ≤
      |diff p q - (log Y-log X)| + ((p:ℝ)+4*q)*rate h := by
  have a : 0 < X := (Nat.two_pow_pos _).trans_le x
  have b : 0 < Y := (Nat.two_pow_pos _).trans_le y
  have g := twos (shift A 0 q) x p
  rw [shift_add,Nat.zero_add,Nat.add_zero] at g
  have l := freq_distance (shift A 0 q) (show 0 < 2^p*X by positivity)
    (show 0 < 3^q*Y by positivity)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat,
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,show p*log 2 + log X - (q*log 3 + log Y) =
      diff p q - (log Y - log X) by unfold diff; ring] at l
  exact (chain (flip g) (chain l (threes A y q))).trans_eq (by ring)

def cost (m n H h X Y : ℕ) : ℝ := allowance m n H h + 4*|log Y-log X| * rate h

private theorem transfer (x : 2^h ≤ X) (y : 2^h ≤ Y) (hn : 0 < n) (b : Accuracy n H)
    (hm : 0 < m) (down : Lower L) (S : Test) (r u i j : ℕ) :
    freq (select L S m r u) Y - freq (select L S m i j) X ≤ cost m n H h X Y := by
  obtain ⟨v,a⟩ := difference hm r i
  obtain ⟨w,c⟩ := difference hm u j
  obtain ⟨p,q,pr,qu,f,g⟩ := inhomogeneous hn b hm (log Y-log X) v w
  have z : freq (shift (select L S m r u) p q) X ≤ freq (select L S m i j) X := by
    apply freq_mono
    rintro t d ⟨l,s⟩
    have k : (t+p+r)%m = (t+i)%m := by
      rw [Nat.add_assoc]
      exact (((pr.add_right _).trans a).add_left t)
    have o : (d+q+u)%m = (d+j)%m := by
      rw [Nat.add_assoc]
      exact (((qu.add_right _).trans c).add_left d)
    exact ⟨down _ _ _ _ l,by rwa [k,o] at s⟩
  have t := (abs_le.mp (move (select L S m r u) x y p q)).1
  unfold cost allowance
  linarith only [z,t,f,mul_le_mul_of_nonneg_right g (rate_pos h).le]

theorem compare_at (x : 2^h ≤ X) (y : 2^h ≤ Y) (hn : 0 < n) (b : Accuracy n H)
    (hm : 0 < m) (down : Lower L) (S : Test) (r u i j : ℕ) :
    |freq (select L S m r u) Y - freq (select L S m i j) X| ≤ cost m n H h X Y := by
  refine abs_sub_le_iff.mpr ⟨transfer x y hn b hm down S r u i j,?_⟩
  have z := transfer y x hn b hm down S i j r u
  unfold cost at z ⊢
  rwa [abs_sub_comm] at z

def main (L S : Test) (m N : ℕ) : ℝ := slots m S / (m:ℝ)^2 * freq L N

/-- The selected fraction through Y is close to its uniform share of
the unrestricted lower-set frequency through X. -/
theorem cutoff (x : 2^h ≤ X) (y : 2^h ≤ Y) (hn : 0 < n) (b : Accuracy n H)
    (hm : 0 < m) (down : Lower L) (S : Test) :
    |freq (select L S m 0 0) Y - main L S m X| ≤ cost m n H h X Y := by
  let z := freq (select L S m 0 0) Y
  let g := fun i j => freq (select L S m i j) X
  have f : |∑ i ∈ range m, ∑ j ∈ range m, (z-g i j)| ≤
      ∑ _i ∈ range m, ∑ _j ∈ range m, cost m n H h X Y := by
    apply (abs_sum_le_sum_abs _ _).trans
    exact sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun j _ => compare_at x y hn b hm down S 0 0 i j)
  unfold g at f
  simp only [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,partition_freq hm] at f
  change |z - slots m S / (m:ℝ)^2 * freq L X| ≤ _
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (m:ℝ)^2)
  rw [← abs_of_pos (by positivity : 0 < (m:ℝ)^2),← abs_mul]
  have t : (m:ℝ)^2*(z-slots m S/(m:ℝ)^2*freq L X) =
      m*((m:ℝ)*z)-slots m S*freq L X := by field_simp
  rw [abs_of_pos (by positivity : 0 < (m:ℝ)^2),t]
  exact f.trans_eq (by ring)

end
end ConjectureLab.Collatz.ClockLaw
