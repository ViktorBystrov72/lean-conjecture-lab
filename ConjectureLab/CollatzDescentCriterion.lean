module

public import ConjectureLab.CollatzDescentPersistent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A criterion that treats escape and nontrivial cycles together

A start that does not reach one has a least value on its
orbit. This value exceeds one and pays its full weight into
the limit. Finite upper bounds below a specified weight can
therefore certify all starts up to the corresponding cutoff.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Descent

noncomputable section

open Finset Filter Peaks

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}
variable {B M : ℕ} {S : Finset ℕ}

theorem fixed_below (p : 0 < x) (h : ¬ ReachesOne step x) :
    ∃ y ≤ x, FixedFloor y := by
  let s := Set.range (fun i => orbit shortcut i x)
  have m : s.Nonempty := ⟨x,0,rfl⟩
  classical
  have f : ∃ y ∈ s, ∀ {z}, z ∈ s → y ≤ z :=
    ⟨Nat.find m,Nat.find_spec m,fun {_} a => Nat.find_min' m a⟩
  obtain ⟨y,hy,b⟩ := f
  obtain ⟨i,rfl⟩ := hy
  have a : orbit shortcut i x ≠ 1 := fun e => h ((reachesOne_iff_shortcut _).mpr ⟨i,e⟩)
  have l := shortcut_positive p i
  refine ⟨_,b (show x ∈ s from ⟨0,rfl⟩),by change 1 < orbit shortcut i x; omega,?_⟩
  exact fun j => b (show orbit shortcut j (orbit shortcut i x) ∈ s from
    ⟨i+j,shortcut_orbit_add i j x⟩)

theorem fixed_lower (h : FixedFloor x) : (x:ℝ)^(-exponent) ≤ witnessMass := by
  have b := atom_sum.le_tsum x (fun i _ => atom_nonneg i)
  rw [atom,ite_eq_left h] at b
  exact b

theorem miss_weight (p : 0 < x) (h : ¬ ReachesOne step x) :
    (x:ℝ)^(-exponent) ≤ witnessMass := by
  obtain ⟨y,l,b⟩ := fixed_below p h
  have a : 0 < y := Nat.zero_lt_of_lt b.1
  exact (Real.rpow_le_rpow_of_nonpos (by positivity) (Nat.cast_le.mpr l)
    (neg_nonpos.mpr exponent_pos.le)).trans (fixed_lower b)

theorem certificate (a : sieve n < (M:ℝ)^(-exponent)) (p : 0 < x) (l : x ≤ M) :
    ReachesOne step x := by
  by_contra h
  exact a.not_ge ((Real.rpow_le_rpow_of_nonpos (by positivity) (Nat.cast_le.mpr l)
    (neg_nonpos.mpr exponent_pos.le)).trans ((miss_weight p h).trans (witness_lower n)))

theorem mass_zero : CollatzConjecture ↔ witnessMass = 0 := by
  constructor
  · intro c
    have e : atom = fun _ => 0 := by
      funext x
      have l : ¬ FixedFloor x := by
        intro a
        obtain ⟨i,h⟩ := (reachesOne_iff_shortcut x).mp (c x (Nat.zero_lt_of_lt a.1))
        exact a.1.not_ge ((a.2 i).trans_eq h)
      simp [atom,l]
    simp [witnessMass,e]
  intro e x p
  by_contra h
  exact (Real.rpow_pos_of_pos (by positivity : (0:ℝ)<x) (-exponent)).not_ge
    ((miss_weight p h).trans_eq e)

theorem sieve_iff : CollatzConjecture ↔ Tendsto sieve atTop (nhds 0) :=
  mass_zero.trans ⟨fun e => e ▸ sieve_limit,fun h => tendsto_nhds_unique sieve_limit h⟩

theorem small_iff : CollatzConjecture ↔ ∀ ε : ℝ, 0 < ε → ∃ n, sieve n < ε := by
  constructor
  · exact fun c _ p => ((sieve_iff.mp c).eventually (gt_mem_nhds p)).exists
  intro c x p
  obtain ⟨n,a⟩ := c ((x:ℝ)^(-exponent)) (by positivity)
  exact certificate a p le_rfl

end
end Descent
end ConjectureLab.Collatz
