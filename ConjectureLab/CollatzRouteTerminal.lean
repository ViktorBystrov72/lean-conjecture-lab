module

public import ConjectureLab.CollatzRouteIterate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Passing from a pointwise majorant to a total mass bound
-/

@[expose] public section
namespace ConjectureLab.Collatz.Route

open Finset
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t : ℕ} {a : Bool} {w v : List Bool}

open Real

namespace Kernel
variable (K : Kernel) (a : Rates) {ρ θ : ℝ} {f : ℕ → ℝ}

theorem finish (p : 128 ≤ m) (l : b ≤ m) (h : Major b m θ f) (ht : 0 ≤ θ)
    (hp : 0 ≤ ρ) (e : ρ + θ = 1) (q : ρ*readout (10*m) ≤ a.κ) :
    (∑ x ∈ active b (2*m), K.evolve a (2*m) m f x) ≤ 1 := by
  obtain ⟨g,hg,c⟩ := h
  have r := sum_combined (compressed_mass p l) (hg.forward l K) hp ht
  rw [e] at r
  apply le_trans _ r
  apply sum_le_sum
  intro x hx
  unfold compressed transfer evolve
  rw [mul_expect,mul_expect,← expect_add_distrib]
  apply expect_le_expect
  intro w hw
  have z := ancestor_slice l hx hw
  have s : Slice b m (m/2) (2*m) w.length := by rw [mem_flips.mp hw]; exact full_slice p l
  exact a.final_bound (fee m x w) (hits (2*m) x w) _ hp e ht q
    (charge_bound s hx).2 (K.bounds _ _ _).1 (K.bounds _ _ _).2 (hg.1 _ z) (c _ z)

theorem compose (n i j : ℕ) (f : ℕ → ℝ) :
    K.evolve a n (i+j) f = K.evolve a n i (K.evolve a (n-i) j f) := by
  funext x
  unfold evolve
  rw [average_append]
  apply expect_congr rfl
  intro u hu
  rw [mul_expect]
  apply expect_congr rfl
  intro v _
  rw [path_append,hits_append,ancestor_append,pow_add,mem_flips.mp hu]
  ring

theorem evolve_nonneg (l : b+k ≤ n) (h : x ∈ active b n)
    (hf : ∀ y ∈ active b (n-k), 0 ≤ f y) : 0 ≤ K.evolve a n k f x := by
  apply expect_nonneg
  intro w hw
  have e := mem_flips.mp hw
  have g := ancestor_active (w := w) (by omega) h
  rw [e] at g
  exact mul_nonneg (mul_nonneg (K.bounds _ _ _).1 (pow_nonneg a.pos.le _)) (hf _ g)

theorem contract (p : 128 ≤ m) (l : b ≤ m) (hf : ∀ y ∈ active b m, 0 ≤ f y) :
    (∑ x ∈ active b (2*m), K.evolve a (2*m) m f x) ≤
      a.r * ∑ y ∈ active b m, f y := by
  rw [← K.transfer_sum l,mul_sum]
  apply sum_le_sum
  intro x hx
  unfold evolve transfer
  rw [mul_expect]
  apply expect_le_expect
  intro w hw
  have u := chunk_marked (w := w) hx (by
    rw [mem_flips.mp hw]
    exact (full_slice p l).fits (by omega) x w hw)
  have v : a.r^hits (2*m) x w ≤ a.r := by
    simpa only [pow_one] using pow_le_pow_of_le_one a.pos.le a.lt.le u
  rw [mul_left_comm a.r,← mul_assoc (K.path (2*m) x w) a.r]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left v (K.bounds _ _ _).1) (hf _ (ancestor_slice l hx hw))

end Kernel

end
end ConjectureLab.Collatz.Route
