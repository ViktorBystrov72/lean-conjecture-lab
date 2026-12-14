module

public import ConjectureLab.CollatzMixedTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Cutting an optimal path at an intermediate odd count

If a cheapest path with d+i odd inputs is cut after d of them,
the prefix is cheapest at its own target. The suffix may have
a time penalty at its endpoint.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace MixedSlopes
open Finset

noncomputable section

open SlopeLaw InverseMass Partners Savings Filter

variable {x y z n m i j t d k r b u p : ℕ}

theorem reduce_unit (pos : 0 < d) (u : ¬3 ∣ y) : y%3^d ∈ units d :=
  mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),
    fun h => u (((Nat.mod_modEq y (3^d)).dvd_iff (dvd_pow_self 3 pos.ne')).mp h)⟩

theorem reduce_best (pos : 0 < d) (u : ¬3 ∣ y) :
    best (y%3^d) d = best y d := by
  rw [best,best,cost_congr (mem_filter.mp (reduce_unit pos u)).2 u (Nat.mod_modEq _ _)]

structure Suffix (i d y t z : ℕ) : Prop where
  length : t ≤ Frontier.worst (d+i)
  unit : ¬3 ∣ z
  small : z < 3^d*2^t
  path : Partners.Path t i z y
  split : best y (d+i) = best z d * gain t i

theorem suffix_exists (pi : 0 < i) (pd : 0 < d) (a : y ∈ units (d+i)) :
    ∃ t z, Suffix i d y t z := by
  obtain ⟨l,u⟩ := mem_filter.mp a
  have ly := mem_range.mp l
  obtain ⟨x,p⟩ := cost_spec (d+i) u
  have px : 0 < x := by
    by_contra! h
    have zero (r : ℕ) : orbit shortcut r 0 = 0 := by
      induction r with
      | zero => rfl
      | succ r ih => exact ih
    have j := p.1
    rw [show x = 0 by omega,zero] at j
    omega
  obtain ⟨r,c⟩ := odd_clock px d
  have h : r ≤ cost (d+i) y := by
    by_contra! lt
    have := oddSteps_mono lt.le x
    rw [p.2,c] at this
    omega
  let z := orbit shortcut r x
  let t := cost (d+i) y - r
  have e : cost (d+i) y = r+t := (Nat.add_sub_of_le h).symm
  have b := p.2
  have g := p.1
  rw [e,oddSteps_add,c] at b
  rw [e,shortcut_orbit_add] at g
  have q : Partners.Path t i z y := ⟨g,Nat.add_left_cancel b⟩
  have uz := unit_target (pd.trans_eq c.symm)
  refine ⟨t,z,⟨(Nat.sub_le _ _).trans (cost_bound _ u),uz,?_,q,?_⟩⟩
  · have div := (shortcut_digit_split t z).2.2
    rw [q.1,q.2] at div
    rw [← Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),div,Nat.div_lt_iff_lt_mul (by positivity)]
    rwa [pow_add] at ly
  · apply le_antisymm _ (transport uz q d)
    rw [best,e,gain_add]
    exact mul_le_mul_of_nonneg_right (gain_le (show Partners.Path r d x z from ⟨rfl,c⟩))
      (gain_pos _ _).le

theorem Suffix.binary (p : Suffix i d y t z) : z%2^t ∈ starts i t :=
  mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)),
    (shortcut_digit_split t z).1.trans p.path.2⟩

theorem Suffix.target (p : Suffix i d y t z) :
    orbit shortcut t (z%2^t) = y%3^i := by
  have b := (shortcut_digit_split t z).2.1
  rwa [p.path.1,p.path.2] at b

theorem Suffix.cost_eq (p : Suffix i d y t z) (pi : 0 < i) :
    cost i (orbit shortcut t (z%2^t)) = cost i y := by
  rw [p.target]
  have u : ¬3 ∣ y := p.path.1 ▸ unit_orbit p.unit t
  exact cost_congr (mem_filter.mp (reduce_unit pi u)).2 u (Nat.mod_modEq _ _)

theorem Suffix.same (p : Suffix i d y t z) (q : Suffix i d x t n)
    (b : z%2^t = n%2^t) (c : z%3^d = n%3^d) : y = x := by
  have m : z ≡ n [MOD 3^d*2^t] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (Routing.pow32 d t)).mp ⟨c,b⟩
  rw [← p.path.1,← q.path.1,m.eq_of_lt_of_lt p.small q.small]

end
end MixedSlopes
end ConjectureLab.Collatz
