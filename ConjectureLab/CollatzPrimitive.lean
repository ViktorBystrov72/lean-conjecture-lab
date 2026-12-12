module

public import ConjectureLab.CollatzSavingTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
public import ConjectureLab.CollatzPartnerBounds

/-!
# Removing all available initial halvings from a class

Identify positive integers if a common iterate of F agrees. Doubling
is injective on the classes. Whenever the saved exponents are bounded,
there is a unique class left after dividing by two as often as possible.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Savings
open Finset

noncomputable section

open Partners Frontier

variable {n m x y z k d j i : ℕ}

/-- Equal after the same number of applications of F. -/
def Same (x y : ℕ) : Prop := ∃ d, orbit grow d x = orbit grow d y

theorem Same.refl (x : ℕ) : Same x x := ⟨0,rfl⟩

theorem Same.symm (a : Same x y) : Same y x := by
  obtain ⟨d,e⟩ := a
  exact ⟨_,e.symm⟩

theorem Same.trans (a : Same x y) (b : Same y z) : Same x z := by
  obtain ⟨d,e⟩ := a
  obtain ⟨j,f⟩ := b
  use d+j
  rw [grow_add,e,← grow_add,add_comm,grow_add,f,← grow_add]

theorem Same.pos (a : Same x y) (px : 0 < x) : 0 < y := by
  obtain ⟨d,e⟩ := a
  exact source_pos (d := d) (k := 0) px (by simpa using e)

theorem Same.together (a : Same x y) (px : 0 < x) : Together x y :=
  (together_iff_grow px (a.pos px)).mpr a

theorem same_scale (j x y : ℕ) : Same (2^j*x) (2^j*y) ↔ Same x y := by
  unfold Same
  simp only [grow_scale,mul_right_inj' (Nat.two_pow_pos j).ne']

theorem Same.scale (a : Same x y) (j : ℕ) : Same (2^j*x) (2^j*y) :=
  (same_scale _ _ _).mpr a

/-- F acts injectively on the classes too. -/
theorem same_iterate (j x y : ℕ) : Same (orbit grow j x) (orbit grow j y) ↔ Same x y := by
  constructor
  · rintro ⟨d,e⟩
    exact ⟨j+d,by rwa [grow_add,grow_add j d y]⟩
  · rintro ⟨d,e⟩
    exact ⟨d,by rw [← grow_add,← grow_add,add_comm,grow_add,e,← grow_add]⟩

theorem Same.iterate (a : Same x y) (j : ℕ) :
    Same (orbit grow j x) (orbit grow j y) := (same_iterate _ _ _).mpr a

def Saves (n k : ℕ) : Prop := ∃ d, Can d k n
def Full (n : ℕ) : Prop := ∀ k, Saves n k
def Primitive (n : ℕ) : Prop := ¬Saves n 1
def Rank (n k : ℕ) : Prop := Saves n k ∧ ¬Saves n (k+1)

theorem saves_iff : Saves n k ↔ ∃ y, Same n (2^k*y) := by
  unfold Saves Can Same
  simp only [grow_scale]
  exact exists_comm

theorem Saves.down (a : Saves n k) (l : j ≤ k) : Saves n j := by
  obtain ⟨d,h⟩ := a
  exact ⟨d,h.down l⟩

theorem saves_zero (n : ℕ) : Saves n 0 := ⟨0,can_zero 0 n⟩

theorem same_saves (a : Same n m) : Saves n k ↔ Saves m k := by
  rw [saves_iff,saves_iff]
  exact ⟨fun ⟨y,b⟩ => ⟨y,a.symm.trans b⟩,fun ⟨y,b⟩ => ⟨y,a.trans b⟩⟩

theorem rank_unique (a : Rank n j) (b : Rank n k) : j = k := by
  rcases lt_trichotomy j k with lt | e | gt
  · exact (a.2 (b.1.down lt)).elim
  · exact e
  · exact (b.2 (a.1.down gt)).elim

theorem rank_exists (a : ¬Full n) : ∃ k, Rank n k := by
  classical
  unfold Full at a
  push Not at a
  obtain ⟨B,b⟩ := a
  let k := Nat.findGreatest (Saves n) B
  have h : Saves n k := Nat.findGreatest_spec (Nat.zero_le _) (saves_zero n)
  refine ⟨k,h,fun bad => ?_⟩
  have lt : k+1 ≤ B := by
    by_contra! lo
    exact b (bad.down (by omega))
  exact (Nat.lt_irrefl k) (Nat.le_findGreatest lt bad)

theorem Rank.bound (a : Rank n k) (b : Saves n j) : j ≤ k := by
  by_contra! high
  exact a.2 (b.down high)

theorem Rank.core (a : Rank n k) :
    ∃ x, Primitive x ∧ Same n (2^k*x) := by
  obtain ⟨x,b⟩ := saves_iff.mp a.1
  refine ⟨x,fun bad => ?_,b⟩
  obtain ⟨y,e⟩ := saves_iff.mp bad
  apply a.2
  exact saves_iff.mpr ⟨y,by rw [pow_add,mul_assoc]; exact b.trans (e.scale k)⟩

theorem Primitive.rank (a : Primitive x) (b : Same n (2^k*x)) : Rank n k := by
  refine ⟨saves_iff.mpr ⟨x,b⟩,fun bad => ?_⟩
  obtain ⟨y,e⟩ := saves_iff.mp bad
  have c := b.symm.trans e
  rw [pow_add,mul_assoc,same_scale] at c
  exact a (saves_iff.mpr ⟨_,c⟩)

theorem Primitive.odd (a : Primitive n) : ¬2 ∣ n := by
  rintro ⟨x,rfl⟩
  apply a
  exact saves_iff.mpr ⟨x,by rw [pow_one]; exact Same.refl _⟩

theorem Primitive.pos (a : Primitive n) : 0 < n := by have := a.odd; omega

theorem Rank.stable (a : Rank n k) :
    ∃ D, ∀ d ≥ D, ∀ j, Can d j n ↔ j ≤ k := by
  obtain ⟨D,h⟩ := a.1
  exact ⟨D,fun d le j =>
    ⟨fun c => a.bound ⟨d,c⟩,fun l => (h.later le).down l⟩⟩

theorem escape_rank (pn : 0 < n) (inj : InjectiveOrbit n) : ∃ k, Rank n k := by
  apply rank_exists
  intro full
  obtain ⟨N,b⟩ := (finite_of_escape pn inj).bddAbove
  obtain ⟨x,a⟩ := saves_iff.mp (full N)
  have h : 2^N*x ≤ N := b (a.together pn)
  have p := a.pos pn
  have px : 0 < x := Nat.pos_of_mul_pos_left p
  exact Nat.lt_two_pow_self.not_ge ((Nat.le_mul_of_pos_right _ px).trans h)

theorem full_of_reach (pn : 0 < n) (r : ReachesOne step n) : Full n := by
  obtain ⟨A,_,a⟩ := after_one pn r
  exact fun k => ⟨_,a (A+210*k) k le_rfl⟩

end
end Savings
end ConjectureLab.Collatz
