module

public import ConjectureLab.CollatzReturnCost
public import ConjectureLab.CollatzDelaySpread

/-!
# A Mersenne start with a smaller partner before its first descent

An affine certificate follows ordinary steps, including each intermediate
even value. Its slope must be even whenever another step is taken.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns

open Delays

variable {m a z b k x u : ℕ}

/-- Follow x + u*i through k steps, with the floor m + a*i. -/
private def traceLine (m a z b : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, x, u => decide (m ≤ x ∧ a ≤ u ∧ x = z ∧ u = b)
  | k+1, x, u =>
    decide (m ≤ x ∧ a ≤ u ∧ u%2 = 0) &&
      traceLine m a z b k (step x) (if x%2=0 then u/2 else 3*u)

private theorem trace_sound (v : traceLine m a z b k x u = true) (i : ℕ) :
    High (m+a*i) (x+u*i) k ∧ orbit step k (x+u*i) = z+b*i := by
  induction k generalizing x u with
  | zero =>
    simp only [traceLine,decide_eq_true_eq] at v
    obtain ⟨l,r,rfl,rfl⟩ := v
    refine ⟨fun j e => ?_,rfl⟩
    rw [Nat.eq_zero_of_le_zero e,orbit]
    exact Nat.add_le_add l (Nat.mul_le_mul_right i r)
  | succ k ih =>
    simp only [traceLine,Bool.and_eq_true,decide_eq_true_eq] at v
    obtain ⟨⟨l,r,o⟩,q⟩ := v
    obtain ⟨h,e⟩ := ih q
    have f : step (x+u*i) = step x + (if x%2=0 then u/2 else 3*u)*i := by
      have d : u*i = 2*(u/2*i) := by rw [← Nat.mul_assoc,show 2*(u/2)=u by omega]
      rw [step,step,show (x+u*i)%2=x%2 by omega]
      split
      · omega
      rw [Nat.mul_assoc]
      omega
    refine ⟨?_,by rwa [orbit,f]⟩
    intro j s
    cases j with
    | zero => exact Nat.add_le_add l (Nat.mul_le_mul_right i r)
    | succ j => rw [orbit,f]; exact h j (by omega)

set_option maxRecDepth 8192 in
/-- The smaller partner has already joined the trajectory by step 396.
This holds on a whole arithmetic progression of starts. -/
theorem mersenne_family (i : ℕ) :
    let n := 2^72-1+2^243*i
    let u := 4167183448250940306623+2^13*3^145*i
    let z := 20025066360332826673654+2*3^154*i
    0 < u ∧ u < n ∧ High n n 396 ∧ orbit step 396 n = z ∧ orbit step 21 u = z := by
  have a : traceLine (2^72-1) (2^243) 20025066360332826673654 (2*3^154)
      396 (2^72-1) (2^243) = true := by decide +kernel
  have b : traceLine 0 0 20025066360332826673654 (2*3^154)
      21 4167183448250940306623 (2^13*3^145) = true := by decide +kernel
  exact ⟨by omega, Nat.add_lt_add_of_lt_of_le (by decide) (Nat.mul_le_mul_right i (by decide)),
    (trace_sound a i).1,(trace_sound a i).2,(trace_sound b i).2⟩

set_option maxRecDepth 8192 in
/-- First descent and first visit to one for the base point, in ordinary time. -/
theorem mersenne_descent :
    High (2^72-1) (2^72-1) 436 ∧
    orbit step 437 (2^72-1) = 4281667096514168664626 ∧
    4281667096514168664626 < 2^72-1 ∧ Arrival (2^72-1) 933 := by
  have a : traceLine (2^72-1) 0 (orbit step 436 (2^72-1)) 0 436 (2^72-1) 0 = true := by
    decide +kernel
  have b : traceLine 2 0 2 0 932 (2^72-1) 0 = true := by decide +kernel
  refine ⟨(trace_sound a 0).1,by decide +kernel,by decide,by decide +kernel,?_⟩
  intro i l
  exact (trace_sound b 0).1 i (Nat.le_of_lt_succ l)

end ConjectureLab.Collatz.Returns
