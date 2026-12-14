module

public import ConjectureLab.CollatzFluxCritical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Tail bounds with a prescribed coefficient

For either eventual estimate, a single finite coefficient
already excludes escape. In this case the two conversion
factors agree in the limit.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Flux

noncomputable section

open Finset Filter Partners Savings Frontier

variable {a b c d e f g h i j k l m n p q r s t u v w x y z D B N : ℕ}

open InverseMass

open Midpoints

variable {H : ℕ} {A : Finset ℕ}

open Peaks

variable {F G : ℕ → ℝ} {α β : ℝ}

variable {C : Finset ℕ}

def Late (α C : ℝ) : Prop :=
  ∀ᶠ x : ℕ in atTop, ∀ t, (orbit shortcut t x:ℝ) ≤ C * (x:ℝ)^α

def Outer (α C : ℝ) : Prop :=
  ∀ᶠ B : ℕ in atTop, ((B:ℝ)+1) * (Real.sqrt (crest B))^α ≤ C

theorem Late.no_escape (h : Late α β) : NoEscape := by
  intro x _ inj
  obtain ⟨n,g⟩ := eventually_atTop.mp h
  obtain ⟨i,l⟩ := (injectiveOrbit_iff_escape x).mp inj n
  let y := orbit shortcut i x
  have a := g y (l i le_rfl)
  obtain ⟨z,k⟩ := exists_nat_gt (β * (y:ℝ)^α)
  obtain ⟨t,r⟩ := (injectiveOrbit_iff_escape x).mp inj z
  have q := r (i+t) (by omega)
  rw [shortcut_orbit_add] at q
  exact k.not_ge ((show (z:ℝ) ≤ orbit shortcut t y by exact_mod_cast q).trans (a t))

theorem Outer.no_escape (a : 0 ≤ α) (h : Outer α β) : NoEscape := by
  intro x p inj
  have c := (survival_positive_iff p).mpr inj
  have b := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const
    (Real.rpow_pos_of_pos c α)
  obtain ⟨B,u,v⟩ := (h.and (b.eventually (eventually_gt_atTop β))).exists
  obtain ⟨j,r⟩ := (injectiveOrbit_iff_escape x).mp inj (B+1)
  have l : survival x ^ 2 ≤ crest B :=
    (survival_below p j).le.trans (path_le_crest p (r j le_rfl))
  have k := (Real.le_sqrt c.le (crest_pos B).le).mpr l
  exact v.not_ge ((mul_le_mul (le_add_of_nonneg_right zero_le_one)
    (Real.rpow_le_rpow c.le k a) (by positivity) (by positivity)).trans u)

theorem Late.outer (a : 0 ≤ α) (b : 0 ≤ β) (h : Late α β) : Outer α β := by
  filter_upwards [(least_limit h.no_escape).eventually h] with B p
  obtain ⟨t,w⟩ := least_cross B
  have e : (B:ℝ)+1 ≤ orbit shortcut t (least B) := by exact_mod_cast w.high
  refine (mul_le_mul_of_nonneg_right (e.trans (p t)) (by positivity)).trans ?_
  rw [mul_assoc,← Real.mul_rpow (by positivity) (by positivity)]
  exact mul_le_of_le_one_right b (Real.rpow_le_one (by positivity) (sqrt_le B) a)

theorem relative_limit (no : NoEscape) (α : ℝ) :
    Tendsto (fun B => ((least B:ℝ) * Real.sqrt (crest B))^α) atTop (nhds 1) := by
  have q := ((ratio_limit.mp no).sqrt).rpow_const (p := α) (Or.inl (by simp))
  simpa only [ratio,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (Nat.cast_nonneg _),
    Real.sqrt_one,Real.one_rpow] using q

end
end Flux
end ConjectureLab.Collatz
