module

public import ConjectureLab.CollatzQueryIntervals
import Mathlib.Tactic.Positivity

/-!
# Counting an entire layer in ordinary time

A layer contains all starts with a prescribed first visit. Between
successive layers the even part is a copy of the earlier layer. The
odd part injects into its members prime to three.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Census

noncomputable section

open Finset Partners Delays

variable {D x y k d : ℕ}

open Classical in
def layer (D : ℕ) := (range (2^D+1)).filter fun x => 0 < x ∧ Arrival x D

def primeLayer (D : ℕ) := (layer D).filter fun x => ¬3 ∣ x

theorem mem_layer : x ∈ layer D ↔ 0 < x ∧ Arrival x D := by
  classical
  rw [layer,mem_filter,mem_range]
  refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
  obtain ⟨t,d,c,rfl⟩ := (first_iff h.1).mp h.2
  have l := Joint.lower_factor x t
  rw [c.path.1,c.path.2,mul_one] at l
  exact Nat.lt_succ_of_le (((Nat.le_mul_of_pos_right _ (by positivity)).trans l).trans
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem mem_prime : x ∈ primeLayer D ↔ x ∈ layer D ∧ ¬3 ∣ x := mem_filter

theorem layer_zero : layer 0 = {1} := by
  ext x
  rw [mem_layer,mem_singleton]
  exact ⟨fun h => h.2.1,by rintro rfl; exact ⟨by decide,rfl,fun i h => by omega⟩⟩

theorem layer_next : x ∈ layer (D+1) ↔ 1 < x ∧ step x ∈ layer D := by
  rw [mem_layer,mem_layer]
  constructor
  · rintro ⟨_,e,b⟩
    have l : 1 < x := b 0 (by omega)
    have v : 0 < step x := by unfold step; split <;> omega
    exact ⟨l,v,e,fun i hi => b (i+1) (by omega)⟩
  rintro ⟨p,_,e,b⟩
  exact ⟨by omega,e,Fusion.AboveUntil.next p b⟩

theorem double_prime (a : x ∈ primeLayer D) : 2*x ∈ primeLayer (D+1) := by
  obtain ⟨l,u⟩ := mem_prime.mp a
  have p := (mem_layer.mp l).1
  rw [mem_prime,layer_next,show step (2*x)=x by simp [step]]
  exact ⟨⟨by omega,l⟩,by omega⟩

theorem prime_mono : Monotone (fun D => (primeLayer D).card) := by
  apply monotone_nat_of_le_succ
  intro D
  exact card_le_card_of_injOn (fun x => 2*x) (fun _ h => double_prime h)
    (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) e)

theorem prime_pos (D : ℕ) : 1 ≤ (primeLayer D).card := by
  refine le_trans ?_ (prime_mono (Nat.zero_le D))
  exact card_pos.mpr ⟨1,mem_prime.mpr ⟨by rw [layer_zero]; simp,by decide⟩⟩

theorem layer_increment (D : ℕ) :
    (layer (D+1)).card ≤ (layer D).card + (primeLayer D).card := by
  rw [← card_filter_add_card_filter_not (s := layer (D+1)) (fun x => x%2=0)]
  apply Nat.add_le_add
  · apply card_le_card_of_injOn step
    · exact fun _ h => (layer_next.mp (mem_filter.mp h).1).2
    intro x a y b e
    rw [step,step,ite_eq_left (mem_filter.mp a).2,ite_eq_left (mem_filter.mp b).2] at e
    have := (mem_filter.mp a).2
    have := (mem_filter.mp b).2
    omega
  apply card_le_card_of_injOn step
  · intro x h
    obtain ⟨l,v⟩ := mem_filter.mp h
    exact mem_prime.mpr ⟨(layer_next.mp l).2,by rw [step,ite_eq_right v]; omega⟩
  intro x a y b e
  rw [step,step,ite_eq_right (mem_filter.mp a).2,ite_eq_right (mem_filter.mp b).2] at e
  omega

theorem layer_gap (D k : ℕ) :
    (layer (D+k)).card ≤ (layer D).card + k*(primeLayer (D+k)).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : (primeLayer (D+k)).card ≤ (primeLayer (D+k+1)).card :=
      prime_mono (Nat.le_succ _)
    have v := Nat.mul_le_mul_left k h
    rw [Nat.succ_mul,show D+k.succ = D+k+1 from rfl]
    exact (layer_increment _).trans (by omega)

end
end ConjectureLab.Collatz.Census
