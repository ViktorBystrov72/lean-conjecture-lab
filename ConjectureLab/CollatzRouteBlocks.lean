module

public import ConjectureLab.CollatzRouteFastWords
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Branching blocks that stay above a fixed target
-/

@[expose] public section
namespace ConjectureLab.Collatz.Route

open Finset
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t : ℕ} {a : Bool} {w v : List Bool}

open Routing Real

variable {d r s z u D B T : ℕ}

/-- A fixed number of odd inputs buys more than one extra binary
digit of branching and saves one shortcut relative to the clock. -/
structure Block (B k : ℕ) : Prop where
  positive : 0 < B
  saving : 210*(k+1) ≤ 419*B
  expands : 3^B < 2^k
  many : ∀ x, ¬3 ∣ x → ∃ S : Finset ℕ, 2^(B/165+2) ≤ S.card ∧
    ∀ y ∈ S, ¬3 ∣ y ∧ Partners.Path k B y x

theorem block_exists : ∃ B k, Block B k := by
  obtain ⟨N,h⟩ := Filter.eventually_atTop.1 fast_words
  let B := 3*(N+3)
  let k := Routing.clock B-1
  have p : 0 < B := by unfold B; omega
  have s : 210*(k+1) ≤ 419*B := by unfold k Routing.clock; omega
  have l : 5*(N+3) ≤ k := by unfold k Routing.clock B; omega
  refine ⟨B,k,p,s,?_,?_⟩
  · apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide) l)
    unfold B
    rw [pow_mul,pow_mul]
    exact pow_lt_pow_left₀ (by decide) (by decide) (by omega)
  intro x hx
  refine ⟨(selected B x).image (padded x k),?_,?_⟩
  · rw [card_image_of_injective _ (padded_injective p x k)]
    exact h B (by unfold B; omega) x
  intro y hy
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
  exact padded_path hx w (by have := (mem_filter.mp hw).2.2; unfold k; omega)

def reserve (k : ℕ) := 2*k+1

theorem high_block (p : 0 < z) (h : 2^reserve k*z ≤ x) :
    3^k*(z+1) ≤ x := by
  unfold reserve at h
  rw [pow_succ,pow_mul,mul_assoc] at h
  exact (Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : (3:ℕ) ≤ 2^2) k)
    (show z+1 ≤ 2*z by omega)).trans h

theorem Block.above (b : Block B k) (p : 0 < z) (h : 2^reserve k*z ≤ x)
    (q : Partners.Path k B y x) :
    x ≤ y ∧ ∀ i < k, z < orbit shortcut i y := by
  have l := high_block p h
  constructor
  · have u := (shortcut_envelope k y).2
    rw [q.1,q.2] at u
    have e := Nat.mul_le_mul_right (x+1) (show 3^B+1 ≤ 2^k from b.expands)
    have s : 3^k ≤ x := (Nat.le_mul_of_pos_right _ (Nat.succ_pos z)).trans l
    by_contra! a
    linarith only [u,e,s,Nat.mul_le_mul_left (3^B) a.le,Nat.two_pow_pos k,
      show 0 < 3^B by positivity]
  intro i hi
  obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le hi.le
  have m := q.1
  rw [e,shortcut_orbit_add] at m
  have r := shortcut_growth j (orbit shortcut i y)
  rw [m] at r
  by_contra! a
  have u := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : j ≤ k))
    (Nat.add_le_add_right a 1)
  have f := Nat.le_mul_of_pos_left (x+1) (Nat.two_pow_pos j)
  omega

end
end ConjectureLab.Collatz.Route
