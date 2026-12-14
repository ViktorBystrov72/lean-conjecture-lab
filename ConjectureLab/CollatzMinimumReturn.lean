module

public import ConjectureLab.CollatzMinimumSeparation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Counting late visits to a finite set

Following the covering argument of rStation paper 229, Section 5,
remember the last point in the common image and the distance to the
next return. This also works when the waiting time before the visit
is arbitrarily large.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Minima

noncomputable section

open Finset Filter Partners Savings OddMass InverseMass Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

def Leg (R : Finset ℕ) (r a b y : ℕ) : Prop :=
  orbit shortcut a r = y ∧ (b = 0 → a = 0) ∧ orbit shortcut (a+b) r ∈ R ∧
    ∀ i, 0 < i → i < a+b → orbit shortcut i r ∉ R

theorem Leg.ordered (f : Leg R r a b y) (g : Leg R r t b z) : t ≤ a := by
  by_contra! h
  have hb : b ≠ 0 := fun e => (show t ≠ 0 by omega) (g.2.1 e)
  exact g.2.2.2 (a+b) (by omega) (by omega) f.2.2.1

theorem Leg.unique (f : Leg R r a b y) (g : Leg R r t b z) : y = z := by
  have h := (f.ordered g).antisymm (g.ordered f)
  exact f.1.symm.trans (h ▸ g.1)

theorem leg_exists (past : ∃ a, ∃ r ∈ R, orbit shortcut a r = y)
    (future : orbit shortcut L y ∈ R) :
    ∃ r ∈ R, ∃ b ≤ L, ∃ a, Leg R r a b y := by
  classical
  have nx : ∃ b, orbit shortcut b y ∈ R := ⟨L,future⟩
  let b := Nat.find nx
  let a := Nat.find past
  obtain ⟨r,m,e⟩ := Nat.find_spec past
  change orbit shortcut a r = y at e
  have hb : orbit shortcut b y ∈ R := Nat.find_spec nx
  refine ⟨r,m,b,Nat.find_min' nx future,a,e,?_,?_,?_⟩
  · intro h
    rw [h] at hb
    exact Nat.eq_zero_of_le_zero (Nat.find_min' past ⟨y,hb,rfl⟩)
  · rwa [shortcut_orbit_add,e]
  intro i hi li m'
  rcases le_or_gt i a with l|l
  · have u : a ≤ a-i := Nat.find_min' past
      ⟨_,m',by rw [← shortcut_orbit_add,Nat.add_sub_of_le l,e]⟩
    omega
  have u : b ≤ i-a := Nat.find_min' nx (m := i-a) (by
    rw [← e,← shortcut_orbit_add,Nat.add_sub_of_le l.le]
    exact m')
  omega

theorem leg_count (h : ∀ y ∈ S, ∃ r ∈ R, ∃ b ≤ L, ∃ a, Leg R r a b y) :
    S.card ≤ R.card * (L+1) := by
  classical
  have ex (y : ℕ) : ∃ r b a, y ∈ S → r ∈ R ∧ b ≤ L ∧ Leg R r a b y := by
    by_cases m : y ∈ S
    · obtain ⟨r,u,b,l,a,e⟩ := h y m
      exact ⟨r,b,a,fun _ => ⟨u,l,e⟩⟩
    exact ⟨0,0,0,fun e => (m e).elim⟩
  choose r b a f using ex
  rw [← card_range (L+1),← card_product]
  apply card_le_card_of_injOn (fun y => (r y,b y))
  · intro y m
    exact mem_product.mpr ⟨(f y m).1,mem_range.mpr (Nat.lt_succ_of_le (f y m).2.1)⟩
  · intro y my z mz same
    obtain ⟨eq,eq'⟩ := Prod.mk.inj same
    have g := (f y my).2.2
    rw [eq,eq'] at g
    exact g.unique (f z mz).2.2

theorem late_visits (h : S ⊆ R)
    (a : ∀ y ∈ S, ∃ x ∈ R, ∃ t ≥ L, orbit shortcut t x = y) :
    S.card ≤ (R.image (orbit shortcut L)).card * (L+1) := by
  apply leg_count
  intro y m
  obtain ⟨x,mx,t,l,e⟩ := a y m
  refine leg_exists ⟨t-L,_,mem_image_of_mem _ mx,?_⟩ (mem_image_of_mem _ (h m))
  rwa [← shortcut_orbit_add,Nat.add_sub_of_le l]

end
end Minima
end ConjectureLab.Collatz
