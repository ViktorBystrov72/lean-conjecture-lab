module

public import ConjectureLab.CollatzLadderWords
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Incidences of large inputs in windows without a counted source

The threshold depends on the location of the large entry within the
window. This keeps the direction of the exceptional displacements.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns

open Finset

variable {Y T : ℕ → ℕ} {m b w n k x t : ℕ}

namespace Ladder

def cut (m b i : ℕ) : ℕ :=
  if 53 ≤ i then 513*m/128 else
  if b < i+41 then 4053*m/1000 else 809*m/200

theorem missed (r : Run Y T) (h : ∀ k, m ≤ orbit step k (Y 0))
    (p : 2^71 ≤ m) (u : b ≤ 74) (f : Y 0 ∉ sources b w) :
    ∃ i ≤ b, min w (cut m b i) < Y i := by
  by_cases y : Y 0 ≤ w
  · have fail : ¬ compatible b T := fun c => f (mem_sources r y c)
    obtain ⟨i,v,j,z,t₁,t₂,t₃⟩ := witness u fail
    refine ⟨i,v,lt_of_le_of_lt (min_le_right _ _) ?_⟩
    have d {a c t : ℕ} := height (a:=a) (c:=c) (t:=t) r h p (by omega : i < 665)
      (by omega : j < 665)
    unfold cut
    split
    · have a : 513*m < 128*Y i := d (t:=2) t₁ (by decide) (by norm_num)
      omega
    rename_i hi
    split
    · rename_i hj
      have a : 4053*m < 1000*Y i := d (t:=13) (t₃ (by omega) hj) (by decide) (by norm_num)
      omega
    have a : 809*m < 200*Y i := d (t:=11) (t₂ (by omega)) (by decide) (by norm_num)
    omega
  exact ⟨0,Nat.zero_le _,lt_of_le_of_lt (min_le_left _ _) (by omega)⟩

theorem windows (r : Run Y T) (h : ∀ k, m ≤ orbit step k (Y 0))
    (p : 2^71 ≤ m) (u : b ≤ 74) (w n : ℕ)
    (inj : Set.InjOn Y (range n)) :
    n ≤ (sources b w).card +
      ∑ j ∈ range (b+1), ((range n).filter fun i => min w (cut m b j) < Y (i+j)).card := by
  classical
  have one (i : ℕ) (_ : i ∈ range n) :
      1 ≤ (if Y i ∈ sources b w then 1 else 0) +
        ∑ j ∈ range (b+1), if min w (cut m b j) < Y (i+j) then 1 else 0 := by
    split
    · exact Nat.le_add_right _ _
    rename_i f
    have g (l : ℕ) : m ≤ orbit step l (Y (i+0)) := by
      rw [add_zero,← (r.follow i).1,← travel]
      exact h _
    obtain ⟨j,v,a⟩ := missed (r.shift i) g p u (by simpa using f : Y (i+0) ∉ sources b w)
    rw [zero_add]
    refine le_trans ?_ (single_le_sum (f:=fun j =>
      if min w (cut m b j) < Y (i+j) then 1 else 0) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (Nat.lt_succ_of_le v)))
    simp only [a,ite_true,le_refl]
  have z := sum_le_sum one
  rw [sum_const,card_range,smul_eq_mul,mul_one,sum_add_distrib,sum_boole,sum_comm] at z
  simp only [sum_boole] at z
  refine z.trans (Nat.add_le_add_right ?_ _)
  exact card_le_card_of_injOn Y (fun i hi => (mem_filter.mp hi).2)
    (inj.mono (filter_subset _ _))

theorem cyclic (r : Run Y T) (h : ∀ k, m ≤ orbit step k (Y 0))
    (p : 2^71 ≤ m) (u : b ≤ 74) (w : ℕ)
    (inj : Set.InjOn Y (range n)) (s : Function.Periodic Y n) :
    n ≤ (sources b w).card +
      ∑ j ∈ range (b+1), (exceed (min w (cut m b j)) Y n).card := by
  refine (windows r h p u w n inj).trans (Nat.add_le_add_left ?_ _)
  apply sum_le_sum
  intro j _
  rw [exceed,card_filter,card_filter]
  exact (period_sum s (fun y => if min w (cut m b j) < y then (1:ℕ) else 0) j).le

end Ladder

theorem High.ladder_windows (a : High m x k) (p : 2^71 ≤ m)
    (c : counts k x = (t,n)) (f : 0 < n) (e : orbit step k x = x)
    (simple : Set.InjOn (fun j => orbit step j x) (range k))
    (u : b ≤ 74) (w : ℕ) :
    n ≤ (Ladder.sources b w).card +
      ∑ j ∈ range (b+1), (largeOdds (min w (Ladder.cut m b j)) x k).card := by
  obtain ⟨Y,T,r,h,inj,s,_,z⟩ := a.ordered_lap (by omega) c f e simple
  exact (Ladder.cyclic r h p u w inj s).trans
    (Nat.add_le_add_left (sum_le_sum (fun _ _ => z _)) _)

theorem High.ladder_population (a : High m x k) (p : 2^71 ≤ m)
    (c : counts k x = (t,n)) (f : 0 < n) (e : orbit step k x = x)
    (simple : Set.InjOn (fun j => orbit step j x) (range k))
    (u : b ≤ 74) (q : 4*m ≤ w) :
    n ≤ (Ladder.sources b w).card + (b+1)*(largeOdds (4*m) x k).card := by
  refine (a.ladder_windows p c f e simple u w).trans (Nat.add_le_add_left ?_ _)
  have d (j : ℕ) (_ : j ∈ range (b+1)) :
      (largeOdds (min w (Ladder.cut m b j)) x k).card ≤ (largeOdds (4*m) x k).card := by
    have l : 4*m ≤ min w (Ladder.cut m b j) := by
      unfold Ladder.cut
      split
      · omega
      split <;> omega
    apply card_le_card
    apply image_mono
    intro i h
    obtain ⟨v,o,t₀⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨v,o,l.trans_lt t₀⟩
  simpa only [sum_const,card_range,smul_eq_mul] using sum_le_sum d

end ConjectureLab.Collatz.Returns
