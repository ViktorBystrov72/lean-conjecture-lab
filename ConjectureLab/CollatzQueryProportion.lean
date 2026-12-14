module

public import ConjectureLab.CollatzQueryBranches
public import ConjectureLab.CollatzDelayInverse

/-!
# Keeping the unit part of a layer

On a multiple of three, replace the first odd input z by 4z+1.
This preserves its initial number of halvings and adds two steps.
The result is a unit. Combining this injection with three branches
in seven more steps bounds a whole layer by a later unit layer.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Census

noncomputable section

open Finset Delays

variable {D x y k : ℕ}

def liftCore : ℕ → ℕ → ℕ
  | 0, x => x
  | j+1, x => if x%2=0 then 2*liftCore j (x/2) else 4*x+1

theorem liftCore_inj (D : ℕ) : Function.Injective (liftCore D) := by
  induction D with
  | zero => exact fun _ _ h => h
  | succ D ih =>
    intro x y h
    rw [liftCore,liftCore] at h
    split at h <;> split at h
    · have := ih (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h)
      omega
    all_goals omega

theorem liftCore_mem (h : x ∈ layer D) (v : 3 ∣ x) :
    liftCore D x ∈ primeLayer (D+2) := by
  induction D generalizing x with
  | zero =>
    rw [layer_zero,mem_singleton] at h
    omega
  | succ D ih =>
    obtain ⟨p,w⟩ := layer_next.mp h
    rw [liftCore]
    split
    · rename_i e
      rw [step,ite_eq_left e] at w
      exact double_prime (ih w (by omega))
    obtain ⟨q,t⟩ := mem_layer.mp h
    obtain ⟨s,d,c,e⟩ := (first_iff q).mp t
    have b := (c.raise p (by omega)).first.2
    rw [show s+2+d = D+1+2 by omega] at b
    exact mem_prime.mpr ⟨mem_layer.mpr ⟨by omega,b⟩,by omega⟩

theorem unit_le (D : ℕ) : (primeLayer D).card ≤ (layer D).card :=
  card_le_card (filter_subset _ _)

theorem layer_split (D : ℕ) :
    (layer D).card ≤ (primeLayer D).card + (primeLayer (D+2)).card := by
  rw [← card_filter_add_card_filter_not (s := layer D) (fun x => ¬3 ∣ x)]
  apply Nat.add_le_add le_rfl
  exact card_le_card_of_injOn (liftCore D)
    (fun _ h => liftCore_mem (mem_filter.mp h).1 (not_not.mp (mem_filter.mp h).2))
    (liftCore_inj D).injOn

theorem unit_cover (D : ℕ) : (layer D).card ≤ (primeLayer (D+9)).card := by
  have l : (primeLayer D).card ≤ (primeLayer (D+2)).card :=
    prime_mono (by omega : D ≤ D+2)
  have t : (primeLayer (D+2)).card * 3 ≤ (primeLayer (D+9)).card := tripling D
  have e := layer_split D
  omega

theorem layer_upper (D k : ℕ) : (layer (D+k)).card ≤ 2^k * (layer D).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc,show D+k.succ = D+k+1 from rfl]
    exact (layer_increment _).trans (by have := unit_le (D+k); omega)

end
end ConjectureLab.Collatz.Census
