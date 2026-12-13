module

public import ConjectureLab.CollatzPeakPower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Exactly one infinite selected chain per escaping component

Two starts are linked if their shortcut orbits intersect. An
infinite chain exists in a component exactly on escape. Its root
is the least start of maximum balance weight in that component.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Peaks

noncomputable section

open Finset Filter Partners Savings Frontier

variable {a b c d e f g h i j k l m n p q r s t u v w x y z D B N : ℕ}

open InverseMass

open Midpoints Periods

variable {H : ℕ} {A : Finset ℕ}

def Ray (x : ℕ) : Prop := 0 < x ∧
  ∀ i, Winner Set.univ (orbit shortcut i x) x i

theorem linked_symm (e : Linked x y) : Linked y x := by
  obtain ⟨i,j,h⟩ := e
  exact ⟨_,_,h.symm⟩

theorem Ray.optimal (h : Ray x) : Optimal x := by
  rintro i d z j u y ⟨rfl,rfl⟩ ⟨p,rfl⟩
  exact (h.2 i).upper (Set.mem_univ _) p

theorem Ray.escape (h : Ray x) : InjectiveOrbit x :=
  ((optimal_iff h.1).mp h.optimal).1

theorem Ray.least (a : Ray x) (b : Linked x y) (e : survival x ≤ survival y) :
    x ≤ y := by
  obtain ⟨i,j,h⟩ := b
  have p := gain_balance (show Path i (oddSteps i x) x (orbit shortcut i x) from ⟨rfl,rfl⟩)
  have q := gain_balance (show Path j (oddSteps j y) y (orbit shortcut i x) from ⟨h.symm,rfl⟩)
  have r := (survival_positive_iff (shortcut_positive a.1 i)).mpr (a.escape.tail i)
  apply (a.2 i).least (Set.mem_univ _) h.symm
  refine ((a.2 i).upper (Set.mem_univ _) h.symm).antisymm ?_
  rw [← p,← q] at e
  exact le_of_mul_le_mul_right e r

theorem Ray.unique (a : Ray x) (b : Ray y) (e : Linked x y) : x = y := by
  have l := a.optimal.strongest y b.1 e
  have r := b.optimal.strongest x a.1 (linked_symm e)
  exact (a.least e r).antisymm (b.least (linked_symm e) l)

theorem ray_of_least (px : 0 < x) (a : Optimal x)
    (b : ∀ y, 0 < y → Linked x y → survival x ≤ survival y → x ≤ y) : Ray x := by
  refine ⟨px,fun i => ⟨⟨Set.mem_univ _,rfl,?_⟩,?_⟩⟩
  · intro z j _ h
    exact a (show Path i (oddSteps i x) x _ from ⟨rfl,rfl⟩)
      (show Path j (oddSteps j z) z _ from ⟨h,rfl⟩)
  intro z j _ h e
  apply b z (source_pos (shortcut_positive px i) h) ⟨_,_,h.symm⟩
  have p := gain_balance (show Path i (oddSteps i x) x (orbit shortcut i x) from ⟨rfl,rfl⟩)
  have q := gain_balance (show Path j (oddSteps j z) z (orbit shortcut i x) from ⟨h,rfl⟩)
  unfold slope at e
  rw [← p,← q,e]

theorem ray_exists (pn : 0 < n) (inj : InjectiveOrbit n) :
    ∃ x, Linked n x ∧ Ray x := by
  classical
  obtain ⟨m,pm,l,_,f,_⟩ := maximal pn inj
  have z : ∃ x, 0 < x ∧ Linked n x ∧ survival m ≤ survival x := ⟨m,pm,l,le_rfl⟩
  obtain ⟨px,e,g⟩ := Nat.find_spec z
  have k : Strongest (Nat.find z) := fun y py b => (f y py (e.trans b)).trans g
  have i := linked_escape px pn (linked_symm e) inj
  refine ⟨_,e,ray_of_least px ((optimal_iff px).mpr ⟨i,k⟩) ?_⟩
  intro y py w a
  exact Nat.find_min' z ⟨py,e.trans w,g.trans a⟩

theorem escape_iff_ray (pn : 0 < n) :
    InjectiveOrbit n ↔ ∃! x, Linked n x ∧ Ray x := by
  constructor
  · intro inj
    obtain ⟨x,e,a⟩ := ray_exists pn inj
    exact ⟨x,⟨e,a⟩,fun _ h => h.2.unique a ((linked_symm h.1).trans e)⟩
  rintro ⟨x,⟨e,a⟩,_⟩
  exact linked_escape pn a.1 e a.escape

end
end Peaks
end ConjectureLab.Collatz
