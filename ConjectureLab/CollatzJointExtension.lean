module

public import ConjectureLab.CollatzJointCount
public import ConjectureLab.CollatzInverseExcess
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Removing terminal errors by extending an escaping orbit
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Joint

noncomputable section

open Finset Filter Savings InverseMass Real ResidueBounds

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

open Periods

def reciprocal (x i : ℕ) : ℝ := 1 / (orbit shortcut i x + (1:ℝ))

def partialCost (x t : ℕ) : ℝ := ∑ i ∈ range t, reciprocal x i

theorem debit_reciprocal (p : 16384 ≤ x) (k : ℕ) :
    debit k x ≤ 3 * (1 / ((x:ℝ)+1)) := by
  have v : (16384:ℝ) ≤ x := by exact_mod_cast p
  apply (debit_le p k).trans
  rw [← mul_div_assoc,div_le_div_iff₀ (by linarith only [v]) (by positivity)]
  linarith only [v]

theorem terminal_reciprocal (p : 16384 ≤ y) :
    log y - log ((y:ℝ)-2) ≤ 3 * (1 / ((y:ℝ)+1)) := by
  have a : (16384:ℝ) ≤ y := by exact_mod_cast p
  have b : (0:ℝ) < y := by linarith only [a]
  have q : 0 < (y:ℝ)-2 := by linarith only [a]
  rw [← log_div b.ne' q.ne']
  apply (log_le_sub_one_of_pos (div_pos b q)).trans
  rw [div_sub_one q.ne',← mul_div_assoc,div_le_div_iff₀ q (by positivity)]
  linarith only [a]

theorem initial_bill (p : 0 < x) (e : InjectiveOrbit x) (u : ¬3 ∣ x)
    (l : n ≤ t) (b : ∀ i < n, 255 ≤ t-(i+1) ∧ grade (orbit shortcut i x) ≤ t-(i+1)) :
    bill t x ≤ (∑ y ∈ vertices x n, tax y) + 3*(partialCost x t - partialCost x n) := by
  have a : Set.InjOn (fun i => orbit shortcut i x) ↑(range n) := Function.Injective.injOn e
  rw [vertices,sum_image a,bill,← sum_range_add_sum_Ico _ l,partialCost,partialCost,
    ← sum_range_add_sum_Ico (reciprocal x) l,add_sub_cancel_left,mul_sum]
  apply add_le_add
  · apply sum_le_sum
    intro i hi
    obtain ⟨f,g⟩ := b i (mem_range.mp hi)
    exact debit_tax _ f g (unit_orbit u i)
  apply sum_le_sum
  intro i _
  exact debit_reciprocal (miss_large p (escapes_miss p e) i) _

theorem extended (p : 0 < x) (e : InjectiveOrbit x) (u : ¬3 ∣ x) (s n : ℕ) :
    ∃ t, s ≤ t ∧ errorTerm s x ≤
      (∑ y ∈ vertices x n, tax y) + 3*(partialCost x (t+1) - partialCost x n) := by
  let t := n + (255+s+(vertices x n).sup grade)
  have l : n ≤ t := Nat.le_add_right _ _
  have f : s ≤ t := by unfold t; omega
  have b (i : ℕ) (w : i < n) :
      255 ≤ t-(i+1) ∧ grade (orbit shortcut i x) ≤ t-(i+1) := by
    have c : grade (orbit shortcut i x) ≤ (vertices x n).sup grade :=
      le_sup (f:=grade) (show orbit shortcut i x ∈ vertices x n from
        mem_image.mpr ⟨i,mem_range.mpr w,rfl⟩)
    unfold t
    omega
  refine ⟨t,f,(error_mono p f).trans ?_⟩
  have h := miss_large p (escapes_miss p e)
  have a (i : ℕ) (_ : i ≤ t) : 2 < orbit shortcut i x :=
    (show 2 < 16384 by decide).trans_le (h i)
  obtain ⟨g,v⟩ := ResidueBounds.transport a
  have z : shifted t x ≤ x := sub_le_self _
    ((by norm_num : (0:ℝ) ≤ 2).trans (offset_floor _ _))
  have c : partialCost x (t+1) = partialCost x t + 1 / (orbit shortcut t x + (1:ℝ)) :=
    sum_range_succ _ _
  change errorTerm t x ≤ _
  rw [c,errorTerm]
  linarith only [v,log_le_log g z,initial_bill p e u l b,terminal_reciprocal (h t)]

theorem extension (p : 0 < x) (e : InjectiveOrbit x) (u : ¬3 ∣ x) (s : ℕ) (v : 0 < ε) :
    ∃ n, errorTerm s x ≤ (∑ y ∈ vertices x n, tax y) + ε := by
  have b : BddAbove (Set.range (partialCost x)) := by
    refine ⟨1300,?_⟩
    rintro _ ⟨t,rfl⟩
    exact orbit_reciprocal_sum p e t
  obtain ⟨n,a⟩ := exists_lt_of_lt_ciSup (f:=partialCost x) (sub_lt_self _ (by positivity : 0 < ε/3))
  obtain ⟨t,_,h⟩ := extended p e u s n
  exact ⟨n,by linarith only [h,a,le_ciSup b (t+1)]⟩

end
end Joint
end ConjectureLab.Collatz
