module

public import ConjectureLab.CollatzStripGrid
public import ConjectureLab.CollatzLaps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A digit-only test using divisible displacements

Request a later pair of consecutive copies at a displacement
divisible by a prescribed integer. Even the weaker request for one
copy rules out eventual periodicity when imposed on every tail.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace PrefixForest
open Finset

noncomputable section

open Choices Partners Savings Frontier Markers Separation Tally

variable {p u x y z k a b r s t : ℕ}

variable {n i d M : ℕ}

theorem Prefix.greater (h : Prefix p x) (px : 0<x) : x < path x p := by
  obtain ⟨r,pos,q⟩ := h
  have m := one_lt_pow₀ (by decide : 1<(3:ℕ)) pos.ne'
  exact (lt_mul_of_one_lt_right px m).trans_le
    ((Nat.le_div_iff_mul_le (by positivity)).mp q.ge)

theorem no_prefix_on_period (px : 0<x) (cy : path x k=x) (dv : k ∣ p) :
    ¬Prefix p x := by
  obtain ⟨d,rfl⟩ := dv
  exact fun c => (c.greater px).ne' (Periods.returns_mul cy d)

theorem distant_pairs (pn : 0<n) (inj : InjectiveOrbit n) (i L M : ℕ) :
    ∃ p > M, ∀ d, 0<d → d ≤ L → ∃ j > i,
      Prefix (p*d) (path n j) ∧ Prefix (p*d) (path n (j+1)) := by
  obtain ⟨p,u,hi,_,h⟩ := block_grid (shortcut_positive pn i) (inj.tail i) L M
  refine ⟨p,hi,fun d pd le => ?_⟩
  obtain ⟨j,t,g⟩ := h d pd le
  refine ⟨i+(j+1),by omega,?_⟩
  rw [path,path,add_assoc i (j+1),shortcut_orbit_add i,shortcut_orbit_add i]
  exact g.pair

theorem escape_iff_digits (pn : 0<n) :
    InjectiveOrbit n ↔ ∀ m > 0, ∃ p j, m ∣ p ∧ m ≤ j ∧ Prefix p (path n j) := by
  constructor
  · intro inj m pos
    obtain ⟨p,_,h⟩ := distant_pairs pn inj m m 0
    obtain ⟨j,l,a,_⟩ := h m pos le_rfl
    exact ⟨p*m,j,dvd_mul_left _ _,l.le,a⟩
  · intro hits
    by_contra rep
    obtain ⟨i,k,pos,loop⟩ := (repeated_iff_cycle n).mp rep
    obtain ⟨p,j,dv,le,h⟩ := hits (k*(i+1)) (by positivity)
    have start := (Nat.le_mul_of_pos_left (i+1) pos).trans le
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (show i ≤ j by omega)
    have cy : path (path n (i+a)) k = path n (i+a) := by
      unfold path
      rw [shortcut_orbit_add]
      exact Periods.returns_after loop a
    exact no_prefix_on_period (shortcut_positive pn _) cy (dvd_trans (dvd_mul_right _ _) dv) h

theorem escape_iff_pairs (pn : 0<n) :
    InjectiveOrbit n ↔ ∀ i L M : ℕ, ∃ p > M, ∀ d, 0<d → d ≤ L → ∃ j > i,
      Prefix (p*d) (path n j) ∧ Prefix (p*d) (path n (j+1)) := by
  refine ⟨distant_pairs pn,fun h => (escape_iff_digits pn).mpr ?_⟩
  intro m pos
  obtain ⟨p,_,g⟩ := h m m 0
  obtain ⟨j,l,a,_⟩ := g m pos le_rfl
  exact ⟨p*m,j,dvd_mul_left _ _,l.le,a⟩

end
end PrefixForest
end ConjectureLab.Collatz
