module

public import ConjectureLab.CollatzFluxLaunch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Exact counts in the exponent of a Mersenne start

The first 2i steps of 2^(2i)-1 are odd, with three even
steps available next. Over every block of 2^m indices i,
the next m inputs then have the exact binomial counts.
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

theorem launch_image (b m : ℕ) :
    (Ico b (b+2^m)).image (fun i => launch i % 2^m) = range (2^m) := by
  ext r
  rw [mem_image,mem_range]
  constructor
  · rintro ⟨i,_,rfl⟩
    exact Nat.mod_lt _ (by positivity)
  exact launch_covers b m r

theorem launch_unique (b m : ℕ) :
    Set.InjOn (fun i => launch i % 2^m) ↑(Ico b (b+2^m)) := by
  apply injOn_of_card_image_eq
  rw [launch_image,card_range,Nat.card_Ico,Nat.add_sub_cancel_left]

theorem launch_count (b m d : ℕ) :
    ((Ico b (b+2^m)).filter fun i => oddSteps m (launch i) = d).card = m.choose d := by
  let f (i : ℕ) := launch i % 2^m
  let I := Ico b (b+2^m)
  let S := I.filter fun i => oddSteps m (launch i) = d
  have j : Set.InjOn f ↑S := (launch_unique b m).mono (filter_subset _ _)
  have h : S.image f = (range (2^m)).filter fun r => oddSteps m r = d := by
    rw [← launch_image b m]
    ext r
    constructor
    · intro a
      obtain ⟨i,l,rfl⟩ := mem_image.mp a
      obtain ⟨e,k⟩ := mem_filter.mp l
      exact mem_filter.mpr ⟨mem_image_of_mem _ e,(shortcut_digit_split m _).1.trans k⟩
    intro a
    obtain ⟨l,k⟩ := mem_filter.mp a
    obtain ⟨i,e,rfl⟩ := mem_image.mp l
    exact mem_image_of_mem f (mem_filter.mpr ⟨e,(shortcut_digit_split m _).1.symm.trans k⟩)
  rw [← parity_classes,← h,card_image_of_injOn j]

def seed (i : ℕ) := 2^(2*i)-1

theorem seed_add (i : ℕ) : seed i + 1 = 2^(2*i) := Nat.sub_add_cancel (Nat.two_pow_pos _)

theorem to_launch (i : ℕ) : Path (2*i+3) (2*i) (seed i) (launch i) := by
  have r : 2^(2*i) ∣ seed i + 1 := (seed_add i) ▸ dvd_refl _
  have h := shortcut_odd_run r
  rw [seed_add,mul_comm _ (2^(2*i))] at h
  have u := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) h
  rw [pow_mul,show 3^2 = 9 by rfl,launch_eq] at u
  have a : Path (2*i) (2*i) (seed i) (2^3 * launch i) :=
    ⟨Nat.add_right_cancel u,oddSteps_run r⟩
  exact a.join (halves 3 _)

theorem after_count (b m d : ℕ) :
    ((Ico b (b+2^m)).filter fun i =>
      oddSteps (2*i+3+m) (seed i) = 2*i+d).card = m.choose d := by
  simpa only [oddSteps_add,(to_launch _).1,(to_launch _).2,Nat.add_right_inj]
    using launch_count b m d

end
end Flux
end ConjectureLab.Collatz
