module

public import ConjectureLab.CollatzHeads
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Reaching fixed targets from large odd cores

Odd inputs with at most two factors of two in 3x+1 admit a short
path with one rise to another such input. Repeating the construction
provides a uniformly bounded number of cancellable rises for each
fixed leading digit problem.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Choices

def Core (x : ℕ) : Prop := x % 2 = 1 ∧ x % 8 ≠ 5

instance (x : ℕ) : Decidable (Core x) := by unfold Core; infer_instance

def pulse (p q x : ℕ) : ℕ := (3*(x / 2^p)+1)/2 / 2^q

def CanPulse (p q x : ℕ) : Prop := (x / 2^p) % 2 = 1 ∧ Core (pulse p q x)

instance (p q x : ℕ) : Decidable (CanPulse p q x) := by unfold CanPulse; infer_instance

private def Options (n : ℕ) : Prop :=
  CanPulse 0 0 n ∨ CanPulse 0 1 n ∨ CanPulse 1 1 n ∨ CanPulse 0 3 n ∨
  CanPulse 1 3 n ∨ CanPulse 4 0 n ∨ CanPulse 5 0 n

private instance (n : ℕ) : Decidable (Options n) := by unfold Options; infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem table : ∀ n : Fin 512, Core n → Options n := by decide +kernel

theorem CanPulse.shift {p q n : ℕ} (h : CanPulse p q n) (k : ℕ) :
    CanPulse p q (n + 2^(p+1+q+3)*k) := by
  have w : 2^(p+1+q+3)*k = 2^p * (2 * (2^q*(8*k))) := by
    rw [pow_add, pow_add, pow_add]
    ring
  unfold CanPulse pulse
  rw [w, Nat.add_mul_div_left _ _ (by positivity)]
  have split : 3*(n / 2^p + 2*(2^q*(8*k)))+1 = 3*(n / 2^p)+1 + 2*(2^q*(24*k)) := by ring
  rw [split, Nat.add_mul_div_left _ _ (by decide), Nat.add_mul_div_left _ _ (by positivity)]
  unfold CanPulse pulse Core at *
  omega

theorem Core.next {x : ℕ} (h : Core x) :
    ∃ p q : ℕ, p+1+q ≤ 6 ∧ CanPulse p q x := by
  let n := x % 512
  have small : Core n := by unfold Core n; unfold Core at h; omega
  have aux : ∃ p q : ℕ, p+1+q ≤ 6 ∧ CanPulse p q n := by
    have opts : Options n := table ⟨n, Nat.mod_lt _ (by decide)⟩ small
    rcases opts with hp | hp | hp | hp | hp | hp | hp
    all_goals exact ⟨_, _, by decide, hp⟩
  obtain ⟨p, q, ht, hp⟩ := aux
  obtain ⟨d, hd⟩ : 2 ^ (p+1+q+3) ∣ 512 :=
    Nat.pow_dvd_pow 2 (show p+1+q+3 ≤ 9 by omega)
  refine ⟨p, q, ht, ?_⟩
  have e : x = n + 2 ^ (p+1+q+3) * (d*(x/512)) := by
    rw [← Nat.mul_assoc, ← hd]
    exact (Nat.mod_add_div x 512).symm
  rw [e]
  exact hp.shift _


theorem Visits.refl (x : ℕ) : Visits x x := ⟨0, rfl⟩

theorem Visits.trans {x y z : ℕ} (h : Visits x y) (g : Visits y z) : Visits x z := by
  obtain ⟨t, p⟩ := h
  obtain ⟨s, q⟩ := g
  exact ⟨_, p.append q⟩

theorem Visits.halves {x y : ℕ} (h : Visits x y) (i : ℕ) : Visits x (y / 2^i) :=
  h.trans ⟨i, Walk.halves i y⟩

theorem CanPulse.walk {p q n : ℕ} (h : CanPulse p q n) : Walk (p+1+q) n (pulse p q n) := by
  have u : Walk 1 (n / 2^p) ((3*(n / 2^p)+1)/2) := ⟨_, .inr ⟨h.1, rfl⟩, rfl⟩
  exact ((Walk.halves p n).append u).append (Walk.halves q _)

theorem pulse_third (p q n : ℕ) : pulse p q n / 3 = n / 2 ^ (p+1+q) := by
  unfold pulse
  rw [Nat.div_div_eq_div_mul _ _ 3, Nat.mul_comm _ 3, ← Nat.div_div_eq_div_mul,
    show (3*(n / 2^p)+1)/2/3 = n / 2^p / 2 by omega, Nat.div_div_eq_div_mul,
    Nat.div_div_eq_div_mul, pow_add, pow_succ, Nat.mul_assoc]

/-- Supply k rises with at most 6k binary operations. Cancelling
any number of the final rises still leaves a legal walk. -/
theorem Core.paths {x : ℕ} (h : Core x) (k : ℕ) :
    ∃ y : ℕ, Core y ∧ x / 2^(6*k) ≤ y ∧ ∀ j ≤ k, Visits x (y / 3^j) := by
  induction k with
  | zero =>
    refine ⟨x, h, by simp, fun j hj => ?_⟩
    simpa [Nat.eq_zero_of_le_zero hj] using Visits.refl x
  | succ k ih =>
    obtain ⟨z, hz, large, paths⟩ := ih
    obtain ⟨p, q, ht, hp⟩ := hz.next
    refine ⟨_, hp.2, ?_, ?_⟩
    · rw [Nat.mul_succ, pow_add, ← Nat.div_div_eq_div_mul]
      calc
        _ ≤ z / 2^6 := Nat.div_le_div_right large
        _ ≤ z / 2^(p+1+q) := Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) ht)
          (by positivity)
        _ ≤ _ := by rw [← pulse_third]; exact Nat.div_le_self _ _
    intro j hj
    cases j with
    | zero =>
      have vz : Visits x z := by simpa using paths 0 (Nat.zero_le _)
      simpa using vz.trans (show Visits z (pulse p q z) from ⟨_, hp.walk⟩)
    | succ j =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, pulse_third, Nat.div_div_eq_div_mul,
        Nat.mul_comm, ← Nat.div_div_eq_div_mul]
      exact (paths j (by omega)).halves _

/-- Every fixed integer is reachable from every sufficiently large core. -/
theorem eventually_visits (m : ℕ) : ∃ N : ℕ, ∀ x ≥ N, Core x → Visits x m := by
  have posCase (u : ℕ) (hu : 0 < u) : ∃ N : ℕ, ∀ x ≥ N, Core x → Visits x u := by
    obtain ⟨N, K, avail⟩ := smooth_prefix_bounded u hu
    refine ⟨N * 2^(6*K), fun x big hx => ?_⟩
    obtain ⟨y, _, large, paths⟩ := hx.paths K
    have high : N ≤ y :=
      le_trans ((Nat.le_div_iff_mul_le (by positivity : 0 < 2^(6*K))).mpr big) large
    obtain ⟨i, j, le, eq⟩ := avail y high
    rw [Nat.mul_comm, ← Nat.div_div_eq_div_mul] at eq
    rw [← eq]
    exact (paths j le).halves i
  rcases Nat.eq_zero_or_pos m with rfl | pos
  · obtain ⟨N, hn⟩ := posCase 1 (by decide)
    exact ⟨N, fun n h e => (hn n h e).half⟩
  exact posCase m pos

end Choices
end ConjectureLab.Collatz
