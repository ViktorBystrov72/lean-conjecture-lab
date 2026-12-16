module

public import ConjectureLab.CollatzHarmonicFactor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A scalar bound for the error of every reciprocal weight

Every coordinate deficit is paid for by the same slack in the
harmonic upper sum. This gives a cutoff using one approximation
to the scalar limit, simultaneously for all positive starts.
-/

@[expose] public section
namespace ConjectureLab.Collatz.OddMass

noncomputable section

open Finset Filter

variable {x u d k X i : ℕ} {q : ℝ}

theorem atom_le_survival (x : ℕ) : atom x ≤ survival x := by
  unfold atom
  split
  · exact le_rfl
  · exact (survival_bounds _).1

theorem term_error (l : x < 32^k) :
    term (5*k) x - atom x ≤ upper k - massLimit := by
  have h : Tendsto (fun n => term (5*k) x - term n x + row n) atTop
      (nhds (term (5*k) x - atom x + massLimit)) :=
    (tendsto_const_nhds.sub (term_limit x)).add row_limit
  rw [le_sub_iff_add_le]
  apply le_of_tendsto h
  apply (eventually_ge_atTop (5*k)).mono
  intro n g
  have a : term (5*k) x - term n x ≤ prefixMass (5*k) k - prefixMass n k := by
    rw [prefixMass,prefixMass,← sum_sub_distrib]
    apply single_le_sum (f := fun z => term (5*k) z - term n z) _ (mem_range.mpr l)
    intro z hz
    apply sub_nonneg.mpr
    apply term_later g
    simpa only [pow_mul,show (2:ℕ)^5=32 by decide] using mem_range.mp hz
  unfold upper
  linarith only [a,row_le n k]

theorem block_term (h : Leader (5*k) u) (l : u < 32^k) :
    term (5*k) u = weight (5*k) u := by
  classical
  have a := h.active (by simpa only [pow_mul,show (2:ℕ)^5=32 by decide] using l)
  rw [term,ite_eq_left a]

theorem beyond_block (p : 0 < u) (l : 32^k ≤ u) (d : ℕ) :
    weight d u ≤ 1/(32:ℝ)^k :=
  (weight_le p d).trans (one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast l))

/-- The right hand side is independent of both the start and the
additional depth. -/
theorem uniform_error (p : 0 < x) (g : 5*k ≤ d) :
    weight d x - survival x ≤ max (1/(32:ℝ)^k) (upper k - massLimit) := by
  obtain ⟨i,u,a⟩ := factor_exists p (5*k)
  apply (sub_le_sub ((weight_strict p).antitone g) (le_refl (survival x))).trans
  apply (a.error_le p).trans
  rcases lt_or_ge u (32^k) with l | l
  · have e := term_error l
    rw [block_term a.leader l] at e
    exact ((sub_le_sub_left (atom_le_survival u) _).trans e).trans (le_max_right _ _)
  · exact ((sub_le_self _ (survival_bounds u).1).trans
      (beyond_block a.leader.pos l _)).trans (le_max_left _ _)

def tolerance (X : ℕ) : ℝ := 1 / (64 * X : ℝ)

/-- These are finite comparisons once the approximation q is supplied. -/
structure Cut (X : ℕ) (q : ℝ) (k : ℕ) : Prop where
  small : 1/(32:ℝ)^k < tolerance X
  sum : upper k < q + 2*tolerance X

def Approx (X : ℕ) (q : ℝ) : Prop := |q - massLimit| ≤ tolerance X

structure Horizon (X k : ℕ) : Prop where
  small : 1/(32:ℝ)^k < 1 / (8 * X : ℝ)
  sum : upper k - massLimit < 1 / (8 * X : ℝ)

theorem exists_cut (p : 0 < X) (a : Approx X q) : ∃ k, Cut X q k := by
  have e : 0 < tolerance X := by unfold tolerance; positivity
  have m : massLimit < q + 2*tolerance X := by linarith only [(abs_le.mp a).1,e]
  have z : Tendsto (fun k : ℕ => 1/(32:ℝ)^k) atTop (nhds 0) := by
    simpa only [div_pow,one_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/32) (by norm_num)
  obtain ⟨k,b,c⟩ := ((z.eventually (gt_mem_nhds e)).and
    (upper_converges.eventually (gt_mem_nhds m))).exists
  exact ⟨k,b,c⟩

theorem Cut.horizon (a : Cut X q k) (p : 0 < X) (h : Approx X q) : Horizon X k := by
  have e : 0 < tolerance X := by unfold tolerance; positivity
  have g : 1 / (8 * X : ℝ) = 8*tolerance X := by unfold tolerance; ring
  constructor
  · linarith only [a.small,e,g]
  · linarith only [a.sum,e,g,(abs_le.mp h).2]

theorem Horizon.bound (a : Horizon X k) (p : 0 < x) (g : 5*k ≤ d) :
    weight d x - survival x < 1 / (8 * X : ℝ) :=
  (uniform_error p g).trans_lt (max_lt a.small a.sum)

theorem Horizon.head (a : Horizon X k) (f : Factor (5*k) x i u)
    (b : 1 / (8 * X : ℝ) ≤ weight (5*k) x) : Head u := by
  have h := b.trans f.le
  have l : u < 32^k := lt_of_not_ge fun le =>
    a.small.not_ge (h.trans (beyond_block f.leader.pos le _))
  have m := (term_error l).trans_lt a.sum
  rw [block_term f.leader l] at m
  by_contra e
  rw [atom,ite_eq_right e,sub_zero] at m
  exact m.not_ge h

end

end ConjectureLab.Collatz.OddMass
