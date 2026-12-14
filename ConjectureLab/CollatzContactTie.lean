module

public import ConjectureLab.CollatzContactCensus
public import ConjectureLab.CollatzFluxParents
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A tie at the maximal slope with two distinct sources
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Contacts

noncomputable section

open Finset Filter Partners Savings OddMass InverseMass Minima Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

/-- Check all possible sources tying or beating a path with t steps
and j odd inputs. The two allowed sources can coincide. -/
def inspect (a b : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,j,y => decide (0 < j ∨ y=a ∨ y=b)
  | t+1,j,y =>
    if t+1 < j then true
    else decide (2^(t+1) < 3^j) && inspect a b t j (2*y) &&
      (if y%3=2 ∧ 0<j then inspect a b t (j-1) (2*(y/3)+1) else true)

theorem inspect_spec (e : inspect a b t j y = true) (p : Path s i z y)
    (l : s ≤ t) (d : i ≤ j) (w : 3^(j-i) ≤ 2^(t-s)) :
    s=t ∧ i=j ∧ (z=a ∨ z=b) := by
  induction t generalizing s i j y with
  | zero =>
    have c := (p.2 ▸ oddSteps_le s z : i ≤ s)
    obtain rfl : s=0 := by omega
    obtain rfl : i=0 := by omega
    have u : j=0 := by
      by_contra! r
      have g := Nat.pow_le_pow_right (by decide : 0 < 3) (show 1 ≤ j by omega)
      simp only [Nat.sub_zero,pow_zero] at w
      omega
    subst j
    have v : z=y := p.1
    simp [inspect] at e
    exact ⟨rfl,rfl,by rwa [v]⟩
  | succ t ih =>
    have c := (p.2 ▸ oddSteps_le s z : i ≤ s)
    have h : j ≤ t+1 := by
      by_contra! u
      have f : 2^(t+1-s) < 3^(j-i) := lt_of_le_of_lt
        (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _)
        (Nat.pow_lt_pow_right (by decide) (by omega))
      exact w.not_gt f
    rw [inspect,ite_eq_right (by omega),Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at e
    cases s with
    | zero =>
      have v : i=0 := by omega
      rw [v,Nat.sub_zero,Nat.sub_zero] at w
      exact (e.1.1.not_ge w).elim
    | succ s =>
      obtain ⟨f,g⟩ := p
      rw [shortcut_orbit_add] at f
      rw [oddSteps_add] at g
      rw [Nat.succ_sub_succ_eq_sub] at w
      rcases Flux.parents f with r|⟨m,r⟩
      · rw [r,show oddSteps 1 (2*y)=0 by simp [oddSteps],Nat.add_zero] at g
        obtain ⟨v,u,q⟩ := ih e.1.2 ⟨r,g⟩ (by omega) d w
        exact ⟨by omega,u,q⟩
      rw [r,show oddSteps 1 (2*(y/3)+1)=1 by simp [oddSteps]] at g
      have v := e.2
      rw [ite_eq_left (show y%3=2 ∧ 0<j from ⟨m,by omega⟩)] at v
      have o : Path s (i-1) z (2*(y/3)+1) := ⟨r,by omega⟩
      obtain ⟨r₁,r₂,q⟩ := ih v o (by omega) (by omega)
        (by rwa [show j-1-(i-1)=j-i by omega])
      exact ⟨by omega,by omega,q⟩

theorem inspect_max (e : inspect a b t j y = true) (p : Path s i z y)
    (d : i ≤ j) (q : gain t j ≤ gain s i) :
    s=t ∧ i=j ∧ (z=a ∨ z=b) := by
  have l : s ≤ t := by
    simpa using time_bound (h := 0) (j := j) (by simpa using d) q
  have r := q
  rw [ratio d l, mul_le_iff_le_one_right (gain_pos s i),gain,
    div_le_one (by positivity)] at r
  exact inspect_spec e p l d (by exact_mod_cast r)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem tie_check : inspect 7435082747 7435082751 34 22 13581056558 = true := by
  decide +kernel

theorem tie_paths :
    Path 34 22 7435082747 13581056558 ∧ Path 34 22 7435082751 13581056558 := by
  unfold Partners.Path
  decide +kernel

theorem tied_maximum (p : Path s i z 13581056558) (d : i ≤ 22) :
    gain 34 22 ≤ gain s i ↔
      s=34 ∧ i=22 ∧ (z=7435082747 ∨ z=7435082751) := by
  refine ⟨inspect_max tie_check p d,?_⟩
  rintro ⟨rfl,rfl,_⟩
  exact le_rfl

theorem tie_choice : Pass 34 0 7435082747 ∧ ¬Pass 34 0 7435082751 := by
  unfold Pass
  rw [tie_paths.1.1,tie_paths.1.2,tie_paths.2.1,tie_paths.2.2,Nat.add_zero]
  refine ⟨⟨?_,?_⟩,fun w => (show ¬7435082751 ≤ 7435082747 by decide)
    (w.tie tie_paths.1 le_rfl rfl)⟩
  · intro z s i p l
    by_contra! a
    obtain ⟨rfl,rfl,_⟩ := (tied_maximum p l).mp a.le
    exact a.ne rfl
  intro z s i p l e
  obtain ⟨_,_,q⟩ := (tied_maximum p l).mp e.symm.le
  omega

theorem tie_dates (n D : ℕ) :
    Delays.Arrival (2^34*n+7435082747) D ↔
      Delays.Arrival (2^34*n+7435082751) D := by
  have p := shift_path tie_paths.1 le_rfl n
  have q := shift_path tie_paths.2 le_rfl n
  simp only [index,Nat.sub_self,pow_zero,mul_one] at p q
  rw [arrival_iff p (by omega),arrival_iff q (by omega)]

end
end Contacts
end ConjectureLab.Collatz
