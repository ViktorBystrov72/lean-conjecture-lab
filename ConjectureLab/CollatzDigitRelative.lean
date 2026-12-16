module

public import ConjectureLab.CollatzDigitCells
public import ConjectureLab.CollatzDigitConcentration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A relative error on each individual pair of residues

The error on one pair is divided by m². No hypothesis on the mass of
the lower set or the density of the basin enters this estimate.
-/

@[expose] public section
namespace ConjectureLab.Collatz.ClockLaw
open Finset Real Synchronization
open scoped Classical
noncomputable section

variable {N n m H r u h : ℕ} {L : Test}

theorem atom_slots (p : r < m) (q : u < m) : slots m (atom r u) = 1 := by
  unfold slots
  rw [sum_eq_single_of_mem r (mem_range.mpr p)]
  · rw [sum_eq_single_of_mem u (mem_range.mpr q)]
    · exact yes ⟨rfl,rfl⟩
    intro j _ g
    exact no (fun z => g z.2)
  intro i _ f
  exact sum_eq_zero (fun _ _ => no (fun z => f z.1))

private theorem weighted {f : ℕ → ℕ → ℝ} {k z l : ℝ}
    (d : ∀ i j a b, f i j ≤ (1+k)*f a b + l)
    (s : (∑ i ∈ range m, ∑ j ∈ range m, f i j) = z)
    (t : z ≤ 1) (v : 0 ≤ k) (w : 0 ≤ l) :
    |(m:ℝ)^2*f 0 0 - z| ≤ k+(m:ℝ)^2*l := by
  have x : (∑ _i ∈ range m, ∑ _j ∈ range m, f 0 0) ≤
      ∑ i ∈ range m, ∑ j ∈ range m, ((1+k)*f i j + l) :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => d 0 0 i j
  have y : (∑ i ∈ range m, ∑ j ∈ range m, f i j) ≤
      ∑ _i ∈ range m, ∑ _j ∈ range m, ((1+k)*f 0 0 + l) :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => d i j 0 0
  simp only [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,s] at x y
  rw [abs_sub_le_iff]
  constructor
  · linarith only [x,mul_le_mul_of_nonneg_left t v]
  rcases le_total ((m:ℝ)^2*f 0 0) 1 with a|a
  · linarith only [y,mul_le_mul_of_nonneg_left a v]
  linarith only [a,t,v,mul_nonneg (sq_nonneg (m:ℝ)) w]

/-- A data-dependent version, in terms of the actual number of changes
of the two first-arrival clocks on the interval. -/
theorem relative_edges (a : 0 < N) (hm : 0 < m) (v : 4*m ≤ n) (b : Accuracy n H)
    (down : Lower L) (p : r < m) (q : u < m) :
    |(m:ℝ)^2*freq (cell L m r u) N - freq L N| ≤
      4*m/n + 144*m*H*(edges N).card/(N:ℝ) := by
  have s := partition_freq hm L (atom r u) N
  rw [atom_slots p q,one_mul] at s
  have g := weighted (cell_move a hm v b down r u) s (freq_bound L N).2
    (by positivity) (by unfold loss; positivity)
  apply g.trans_eq
  unfold loss
  field_simp

/-- The range of m is the same as in the absolute total-variation
bound. The normalization here is stronger for small residue sets. -/
theorem relative (x : 2^h ≤ N) (hm : 0 < m) (v : 4*m ≤ n) (b : Accuracy n H)
    (down : Lower L) (p : r < m) (q : u < m) :
    |(m:ℝ)^2*freq (cell L m r u) N - freq L N| ≤
      4*m/n + 144*m*H*2^201/√((h:ℝ)+1) := by
  have a := (Nat.two_pow_pos h).trans_le x
  apply (relative_edges a hm v b down p q).trans
  apply add_le_add le_rfl
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (edge_upper x) (show (0:ℝ) ≤ m*H by positivity)]

end
end ConjectureLab.Collatz.ClockLaw
