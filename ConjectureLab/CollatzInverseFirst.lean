module

public import ConjectureLab.CollatzInverseSlopes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Compression for first arrivals with different times

Choosing one start per arrival time leaves a sparse family. After
a fixed number of shortcuts, two paths still headed for their first
arrival must remain distinct. The short paths cost at most one index
per time. Large dummy values allow us to omit arbitrary indices.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace InverseMass
open Finset

noncomputable section

open Partners Savings Filter

variable {x y z n m i j t d k r b u p : ℕ}

variable {X L : ℕ → ℕ}

/-- The first visit to the target is exactly at the stated time. -/
def First (y t x : ℕ) : Prop :=
  orbit shortcut t x = y ∧ ∀ i < t, orbit shortcut i x ≠ y

theorem First.shift (a : First y t x) (le : k ≤ t) :
    First y (t-k) (orbit shortcut k x) := by
  refine ⟨by rw [← shortcut_orbit_add,Nat.add_sub_of_le le,a.1],?_⟩
  intro i l
  rw [← shortcut_orbit_add]
  exact a.2 _ (by omega)

theorem First.time (a : First y t x) (h : First y r x) : t = r := by
  rcases lt_trichotomy t r with l | e | l
  · exact (h.2 _ l a.1).elim
  · exact e
  · exact (a.2 _ l h.1).elim

theorem First.separate (a : First y t x) (h : First y r z)
    (u : k ≤ t) (v : k ≤ r)
    (e : orbit shortcut k x = orbit shortcut k z) : t = r := by
  have f := a.shift u
  rw [e] at f
  have := f.time (h.shift v)
  omega

private theorem reserve (d : ℕ) : 8^d*(5*d) + 32*216^d ≤ 32*243^d := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    have le := Nat.pow_le_pow_left (by decide : 8 ≤ 243) d
    rw [pow_succ,pow_succ,pow_succ]
    linarith only [ih,le,Nat.zero_le (8^d*(5*d)),Nat.zero_le (243^d)]

/-- At index i we can substitute any integer at least 32^(i+1)
for a missing first arrival. -/
theorem first_sparse (mono : StrictMono L)
    (a : ∀ i, First y (L i) (X i) ∨ 32^(i+1) ≤ X i) : SparseTrace X := by
  intro d s small
  let f := orbit shortcut (5*d)
  let long := s.filter fun i => 5*d ≤ i
  have good (i) (hi : i ∈ long) : First y (L i) (X i) := by
    obtain ⟨si,li⟩ := mem_filter.mp hi
    exact (a i).resolve_right fun l => (small i si).not_ge
      ((Nat.pow_le_pow_right (by decide : 0 < 32) (show d+1 ≤ i+1 by omega)).trans l)
  have wait (i) (hi : i ∈ long) : 5*d ≤ L i :=
    (mem_filter.mp hi).2.trans (mono.id_le i)
  have sep (i) (hi : i ∈ long) (j) (hj : j ∈ long) (e : f (X i) = f (X j)) : i = j :=
    mono.injective ((good i hi).separate (good j hj) (wait i hi) (wait j hj) e)
  have bound : ∀ x ∈ long.image X, x < 2^(5*d)*32 := by
    rw [pow_mul]
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (small i (mem_filter.mp hi).1).trans_eq (pow_succ 32 d)
  have inj : Set.InjOn f ↑(long.image X) := by
    intro z hz w hw e
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
    rw [sep i hi j hj e]
  have cnt := shortcut_compression bound inj (3*d)
  have uniq : Set.InjOn X ↑long := fun i hi j hj e => sep i hi j hj (congrArg f e)
  rw [card_image_of_injOn uniq,pow_mul,pow_mul,pow_mul,← mul_pow] at cnt
  change 8^d * long.card ≤ (216^d + 243^d)*32 at cnt
  have early : (s.filter fun i => ¬5*d ≤ i).card ≤ 5*d := by
    exact (card_le_card (t := range (5*d)) fun i h =>
      mem_range.mpr (lt_of_not_ge (mem_filter.mp h).2)).trans (card_range _).le
  rw [← card_filter_add_card_filter_not (s := s) (fun i => 5*d ≤ i),Nat.mul_add]
  change 8^d*long.card + _ ≤ _
  linarith only [cnt,Nat.mul_le_mul_left (8^d) early,reserve d]

end
end InverseMass
end ConjectureLab.Collatz
