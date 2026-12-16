module

public import ConjectureLab.CollatzDigitSelection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A total variation bound for the joint clock residues

All sets of residues and all lower sets of clock pairs are allowed at
once. The modulus may vary with the number of inputs.
-/

@[expose] public section
namespace ConjectureLab.Collatz.ClockLaw
open Finset Real Synchronization
open scoped Classical
noncomputable section

variable {N n H m h : ℕ} {L : Test}

def slots (m : ℕ) (S : Test) : ℝ :=
  ∑ i ∈ range m, ∑ j ∈ range m, mark (S i j)

private theorem rotate (p : 0 < m) (f : ℕ → ℝ) (t : ℕ) :
    (∑ i ∈ range m, f ((t+i)%m)) = ∑ i ∈ range m, f i := by
  refine sum_bij (fun i _ => (t+i)%m) (fun _ _ => mem_range.mpr (Nat.mod_lt _ p))
    ?_ ?_ (fun _ _ => rfl)
  · intro i l j b e
    have a : t+i ≡ t+j [MOD m] := e
    exact (a.add_left_cancel' t).eq_of_lt_of_lt (mem_range.mp l) (mem_range.mp b)
  intro i l
  obtain ⟨z,e⟩ := difference p t i
  refine ⟨z%m,mem_range.mpr (Nat.mod_lt _ p),?_⟩
  rw [Nat.add_mod_mod,Nat.add_comm]
  exact (show (z+t)%m=i%m from e).trans (Nat.mod_eq_of_lt (mem_range.mp l))

private theorem partition (hm : 0 < m) (L S : Test) {x : ℕ} (p : 0 < x) :
    (∑ i ∈ range m, ∑ j ∈ range m, obs (select L S m i j) x) = slots m S * obs L x := by
  by_cases q : ReachesOne step x
  · obtain ⟨t,d,v⟩ := Digit.first_of_reaches p q
    simp only [obs_of_first _ v,select]
    by_cases l : L t d
    · rw [yes l,mul_one]
      simp only [l,true_and]
      have z (a : ℕ) := rotate hm (fun y => mark (S a y)) d
      simp only [z]
      exact rotate hm (fun a => ∑ j ∈ range m, mark (S a j)) t
    simp [mark,l]
  have y (R : Test) : obs R x = 0 := by
    apply no
    rintro ⟨_,_,w,_⟩
    exact q ⟨_,w.2.1⟩
  simp [y]

private theorem interchange (f : ℕ → ℕ → ℕ → ℝ) (m N : ℕ) :
    (∑ i ∈ range m, ∑ j ∈ range m, ∑ k ∈ range N, f i j k) =
      ∑ k ∈ range N, ∑ i ∈ range m, ∑ j ∈ range m, f i j k := by
  rw [sum_comm (s:=range N) (t:=range m)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem partition_freq (hm : 0 < m) (L S : Test) (N : ℕ) :
    (∑ i ∈ range m, ∑ j ∈ range m, freq (select L S m i j) N) =
      slots m S * freq L N := by
  unfold freq count
  simp only [← sum_div]
  rw [interchange (fun i j k => obs (select L S m i j) (k+1)) m N,
    ← mul_div_assoc,mul_sum]
  exact congrArg (fun a : ℝ => a/N) (sum_congr rfl fun k _ => partition hm L S (Nat.succ_pos k))

/-- A finite, uniform estimate. The input size N need not be a power of two.
The denominator is N, even if only some starts reach one. -/
theorem uniform (h₀ : 2^h ≤ N) (hn : 0 < n) (b : Accuracy n H)
    (hm : 0 < m) (down : Lower L) (S : Test) :
    |freq (fun t d => L t d ∧ S (t%m) (d%m)) N -
      slots m S / (m:ℝ)^2 * freq L N| ≤ allowance m n H h := by
  let z := freq (select L S m 0 0) N
  let g := fun i j => freq (select L S m i j) N
  have f : |∑ i ∈ range m, ∑ j ∈ range m, (z-g i j)| ≤
      ∑ _i ∈ range m, ∑ _j ∈ range m, allowance m n H h := by
    apply (abs_sum_le_sum_abs _ _).trans
    exact sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun j _ => compare h₀ hn b hm down S 0 0 i j)
  unfold g at f
  simp only [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,partition_freq hm] at f
  change |z - slots m S / (m:ℝ)^2 * freq L N| ≤ _
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (m:ℝ)^2)
  rw [← abs_of_pos (by positivity : 0 < (m:ℝ)^2),← abs_mul]
  have a : (m:ℝ)^2*(z-slots m S/(m:ℝ)^2*freq L N) =
      m*((m:ℝ)*z)-slots m S*freq L N := by field_simp
  rw [abs_of_pos (by positivity : 0 < (m:ℝ)^2),a]
  exact f.trans_eq (by ring)

end
end ConjectureLab.Collatz.ClockLaw
