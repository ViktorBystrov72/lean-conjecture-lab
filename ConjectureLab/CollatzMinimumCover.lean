module

public import ConjectureLab.CollatzMinimumReturn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A finite bound on all different small minimizing targets

Only the first 5k depths might be too short to use a
common image. Both starts and targets fit in the same box.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Minima

noncomputable section

open Finset Filter Partners Savings OddMass InverseMass Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

theorem thin (S : Finset ℕ) (f : ℕ → ℕ) :
    ∃ R ⊆ S, Set.InjOn f ↑R ∧ (S.image f).card = R.card := by
  classical
  have e (y : ℕ) : ∃ x, y ∈ S.image f → x ∈ S ∧ f x = y := by
    by_cases h : y ∈ S.image f
    · obtain ⟨x,m,t⟩ := mem_image.mp h
      exact ⟨x,fun _ => ⟨m,t⟩⟩
    exact ⟨0,fun t => (h t).elim⟩
  choose g w using e
  refine ⟨(S.image f).image g,?_,?_,?_⟩
  · intro z h
    obtain ⟨y,m,rfl⟩ := mem_image.mp h
    exact (w y m).1
  · intro u hu v hv b
    obtain ⟨y,my,rfl⟩ := mem_image.mp hu
    obtain ⟨z,mz,rfl⟩ := mem_image.mp hv
    rw [(w y my).2,(w z mz).2] at b
    exact congrArg g b
  · symm
    exact card_image_of_injOn (fun y my z mz b =>
      (w y my).2.symm.trans ((congrArg f b).trans (w z mz).2))

theorem image_bound (k : ℕ) :
    8^k * ((range (32^(k+1))).image (orbit shortcut (5*k))).card ≤ 64*243^k := by
  obtain ⟨R,a,b,h⟩ := thin (range (32^(k+1))) (orbit shortcut (5*k))
  rw [h]
  have l (x) (m : x ∈ R) : x < 2^(5*k)*32 := by
    rw [pow_mul]
    exact (mem_range.mp (a m)).trans_eq (pow_succ 32 k)
  have c := shortcut_compression l b (3*k)
  rw [pow_mul,pow_mul,pow_mul,← mul_pow] at c
  change 8^k * R.card ≤ (216^k + 243^k)*32 at c
  have := Nat.pow_le_pow_left (show 216 ≤ 243 by decide) k
  omega

def seen (D : ℕ) := (range D).image target

theorem mem_seen : y ∈ seen D ↔ ∃ d < D, target d = y := by simp [seen]

theorem reachable (m : y ∈ seen D) :
    ∃ d < D, target d = y ∧ ∃ x : ℕ, (x:ℝ) ≤ normalized D ∧
      ∃ t ≥ d, orbit shortcut t x = y := by
  obtain ⟨d,l,rfl⟩ := mem_seen.mp m
  obtain ⟨x,p,e⟩ := attained d
  exact ⟨d,l,rfl,x,(source_bound e).trans (normalized_strict l).le,
    time d,time_ge d,(target_path p e).1⟩

theorem seen_count (h : normalized D < 32^(k+1)) (a : S ⊆ seen D)
    (b : ∀ y ∈ S, y < 32^(k+1)) :
    8^k * S.card ≤ 65*243^k*(5*k+1) := by
  let U := seen (5*k)
  have l : (S \ U).card ≤
      ((range (32^(k+1))).image (orbit shortcut (5*k))).card * (5*k+1) := by
    apply late_visits
    · intro y m
      exact mem_range.mpr (b _ (mem_sdiff.mp m).1)
    intro y m
    obtain ⟨w,n⟩ := mem_sdiff.mp m
    obtain ⟨d,_,e,x,s,t,q,u⟩ := reachable (a w)
    have r : 5*k ≤ d := le_of_not_gt fun lt => n (mem_seen.mpr ⟨d,lt,e⟩)
    exact ⟨x,mem_range.mpr (by exact_mod_cast s.trans_lt h),t,r.trans q,u⟩
  have c : S.card ≤ U.card + (S \ U).card :=
    (card_le_card (show S ⊆ U ∪ (S \ U) by intro y m; simp; tauto)).trans (card_union_le _ _)
  have v : U.card ≤ 5*k := card_image_le.trans (card_range _).le
  have w := Nat.mul_le_mul_left (8^k) l
  rw [← mul_assoc] at w
  have z := w.trans (Nat.mul_le_mul_right _ (image_bound k))
  have j := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 8 ≤ 243) k)
    (v.trans (Nat.le_succ _))
  rw [show 65*243^k*(5*k+1) = 243^k*(5*k+1) + 64*243^k*(5*k+1) by ring]
  exact (Nat.mul_le_mul_left _ c).trans (by rw [mul_add]; exact Nat.add_le_add j z)

end
end Minima
end ConjectureLab.Collatz
