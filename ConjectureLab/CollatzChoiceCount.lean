module

public import ConjectureLab.CollatzChoiceMachine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Choose
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A power saving for paths with optional binary deletion

The finite language indexed by a binary length gives a set of exceptional
residues independent of the size of the input. The bound counts starts
that admit even one path with too many rises.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Choices
open Finset

/-- A residue is exceptional if a high-rise description maps a
representative to an integer. We only need this necessary condition. -/
def Heavy (t a r : ℕ) : Prop :=
  ∃ w ∈ language t (.go 0), w.length = t ∧ a < rises w ∧
    ∃ x y : ℕ, x % 2 ^ t = r ∧ Maps w x y

noncomputable def residues (t a : ℕ) : Finset ℕ := by
  classical
  exact (range (2 ^ t)).filter (Heavy t a)

theorem mem_residues {t a r : ℕ} :
    r ∈ residues t a ↔ r < 2 ^ t ∧ Heavy t a r := by
  classical
  simp [residues]

theorem Walk.exception {t x y a q : ℕ} (h : Walk t x y) (small : x < 2 ^ t * q)
    (tall : 3 ^ a * q ≤ y) : x % 2 ^ t ∈ residues t a := by
  obtain ⟨w, len, eq, bound⟩ := h.encode
  have many : a < rises w := by
    by_contra! le
    exact (not_lt_of_ge (le_trans (Nat.mul_le_mul_right q
      (Nat.pow_le_pow_right (by decide : 0 < 3) le)) tall)) (bound q small)
  obtain ⟨v, same, min⟩ := minimal_exists w
  have hv := same.1.symm.trans len
  refine mem_residues.mpr ⟨Nat.mod_lt _ (Nat.pow_pos (by decide)), v, ?_, hv,
    same.2.1 ▸ many, x, y, rfl, same.transfer eq⟩
  rw [← hv]
  exact min.accepted.mem

theorem residue_mass (t a : ℕ) :
    (residues t a).card * 2 ^ a ≤ mass (language t (.go 0)) := by
  classical
  let S := residues t a
  have key (r : ℕ) (h : r ∈ S) : Heavy t a r := (mem_residues.mp h).2
  unfold Heavy at key
  choose! f mem lenAnd using key
  have inj : Set.InjOn f S := by
    intro r hr s hs eq
    obtain ⟨len, _, x, y, rx, hx⟩ := lenAnd r hr
    obtain ⟨_, _, u, v, su, hu⟩ := lenAnd s hs
    rw [← eq] at hu
    have same := hx.residue hu
    rw [len] at same
    exact rx.symm.trans (Eq.trans same su)
  calc
    S.card * 2 ^ a = ∑ _r ∈ S, 2 ^ a := by simp
    _ ≤ ∑ r ∈ S, 2 ^ rises (f r) :=
      sum_le_sum fun r hr => Nat.pow_le_pow_right (by decide) (lenAnd r hr).2.1.le
    _ = ∑ w ∈ S.image f, 2 ^ rises w := by rw [sum_image inj]
    _ ≤ mass (language t (.go 0)) :=
      sum_le_sum_of_subset (image_subset_iff.mpr fun r hr => mem r hr)

theorem residue_bound (t a : ℕ) :
    100 ^ t * ((residues t a).card * 2 ^ a) ≤ 2 * 309 ^ t :=
  (Nat.mul_le_mul_left _ (residue_mass t a)).trans (root_bound t)

/-- An integer version of the strict inequality
(309/100) / 2^(1+63/100) < 1. -/
theorem rate : 309 ^ 100 * 8 ≤ 7 * 100 ^ 100 * 2 ^ 163 := by decide +kernel

theorem residue_power (j : ℕ) :
    (residues (100*j) (63*j)).card * 8 ^ j ≤ 2 * 2 ^ (100*j) * 7 ^ j := by
  have raw := Nat.mul_le_mul_right (8 ^ j) (residue_bound (100*j) (63*j))
  have grow := Nat.pow_le_pow_left rate j
  rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at grow
  rw [mul_assoc 2 (309 ^ (100*j))] at raw
  have both := raw.trans (Nat.mul_le_mul_left 2 grow)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 100 ^ (100*j) * 2 ^ (63*j) by positivity)
  rw [show 163*j = 100*j+63*j by omega, pow_add] at both
  convert both using 1 <;> ring


/-- On a full binary block simultaneous contraction fails only on a
power-saving exceptional set, even if deletion is chosen adaptively. -/
theorem binary_block (j : ℕ) :
    ∃ E : Finset ℕ, E.card * 8 ^ j ≤ 2 * 2 ^ (100*j) * 7 ^ j ∧
      ∀ n < 2 ^ (100*j), n ∉ E → ∀ y, Walk (100*j) n y → y < 3 ^ (63*j) := by
  refine ⟨_, residue_power j, fun n hn out y path => ?_⟩
  by_contra! big
  have h := path.exception (a := 63*j) (q := 1) (by simpa using hn) (by simpa using big)
  exact out (by rwa [Nat.mod_eq_of_lt hn] at h)

theorem target_decay (j : ℕ) :
    3 ^ (63*j) * 100 ^ j ≤ 2 ^ (100*j) * 91 ^ j := by
  have h := Nat.pow_le_pow_left
    (show 3 ^ 63 * 100 ≤ 2 ^ 100 * 91 by decide +kernel) j
  rwa [mul_pow, mul_pow, ← pow_mul, ← pow_mul] at h

end Choices
end ConjectureLab.Collatz
