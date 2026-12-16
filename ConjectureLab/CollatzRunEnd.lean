module

public import ConjectureLab.CollatzReturnObstruction

/-!
# When a rising start first meets its predecessor

Let r be the number of trailing binary ones in x. The pair x, x-1
remains consecutive at times 0, 2, ..., 2r-2. A single bit of the
remaining quotient decides whether the first meeting is at 2r+1.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns

open Contacts

variable {x y q s H : ℕ}

/-- After each pair of ordinary steps the original gap is one again. -/
theorem neighbors (e : x+1 = 2^(s+1)*q) :
    orbit step (2*s) x + 1 = 2*(3^s*q) ∧
    orbit step (2*s) (x-1) + 1 = orbit step (2*s) x ∧
    ∀ t < 2*s, orbit step t x ≠ orbit step t (x-1) := by
  induction s generalizing x q with
  | zero =>
    simp only [pow_zero,one_mul,mul_zero,orbit]
    rw [pow_one] at e
    exact ⟨e,by omega,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ s ih =>
    rw [pow_succ',Nat.mul_assoc] at e
    have b : 4 ∣ x+1 := ⟨2^s*q,by rw [pow_succ',Nat.mul_assoc 2 (2^s)] at e; omega⟩
    let z := (3*x+1)/2
    have a : orbit step 2 x = z := by
      simp only [orbit,step,z]
      split_ifs <;> omega
    have c : orbit step 2 (x-1) = z-1 := by
      simp only [orbit,step,z]
      split_ifs <;> omega
    have f : z+1 = 2^(s+1)*(3*q) := by
      unfold z
      rw [Nat.mul_left_comm]
      omega
    obtain ⟨u,v,w⟩ := ih f
    rw [show 2*(s+1)=2+2*s by omega,travel,travel 2 (2*s) (x-1),a,c,pow_succ,Nat.mul_assoc]
    refine ⟨u,v,?_⟩
    intro t l
    rcases (show t=0 ∨ t=1 ∨ 2 ≤ t by omega) with rfl|rfl|h
    · simp only [orbit]; omega
    · simp only [orbit,step]; split_ifs <;> omega
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [travel,travel 2 j (x-1),a,c]
    exact w j (by omega)

/-- The last comparison is between 4m+1 and 4m. It succeeds iff m is odd. -/
theorem first_neighbors (e : x+1 = 2^(s+1)*q) (o : q%2=1) :
    (∀ t < 2*(s+1)+1, orbit step t x ≠ orbit step t (x-1)) ∧
    (orbit step (2*(s+1)+1) x = orbit step (2*(s+1)+1) (x-1) ↔
      (3^(s+1)*q)%4 = 1) := by
  obtain ⟨a,b,c⟩ := neighbors e
  have p : 3^s%2=1 := by rw [Nat.pow_mod]; simp
  have l : (3^s*q)%2=1 := by rw [Nat.mul_mod,p,o]
  have w : orbit step (2*s) x % 4 = 1 := by omega
  have local_pair : ∀ j < 3,
      orbit step j (orbit step (2*s) x) ≠ orbit step j (orbit step (2*s) (x-1)) := by
    intro j h
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl
    · rw [orbit,orbit]; omega
    · simp only [orbit,step]; split_ifs <;> omega
    simp only [orbit,step]
    split_ifs <;> omega
  rw [show 2*(s+1)+1=2*s+3 by omega]
  constructor
  · intro t h
    by_cases g : t < 2*s
    · exact c t g
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2*s ≤ t by omega)
    rw [travel,travel (2*s) j (x-1)]
    exact local_pair j (by omega)
  rw [travel,travel (2*s) 3 (x-1),pow_succ',Nat.mul_assoc]
  simp only [orbit,step]
  split_ifs <;> omega

private theorem remains (h : ReachesOne step x) (j : ℕ) :
    ReachesOne step (orbit step j x) := by
  induction j generalizing x with
  | zero => exact h
  | succ j ih =>
    apply ih
    obtain ⟨i,p⟩ := h
    cases i with
    | zero => rw [orbit] at p; rw [p]; exact ⟨2,rfl⟩
    | succ i => exact ⟨i,p⟩

/-- A smaller visitor may omit the first halving of x-1. -/
theorem half_partner (e : x+1 = 2^(s+1)*q) (o : q%2=1) (r : (3^(s+1)*q)%4=1) :
    orbit step (2*(s+1)+1) x = orbit step (2*(s+1)) ((x-1)/2) := by
  have h := ((first_neighbors e o).2).mpr r
  rw [pow_succ',Nat.mul_assoc] at e
  rw [h,orbit,step,ite_eq_left (by omega)]

/-- Omitting the first three operations of x-1 gives the visitor
(3x-1)/4 when the initial run has at least two odd inputs. -/
theorem three_quarters_partner (e : x+1 = 2^(s+2)*q) (o : q%2=1)
    (r : (3^(s+2)*q)%4=1) :
    orbit step (2*(s+2)+1) x = orbit step (2*s+2) ((3*x-1)/4) := by
  have h := ((first_neighbors e o).2).mpr r
  rw [pow_add,Nat.mul_comm (2^s),Nat.mul_assoc] at e
  rw [h,show 2*(s+2)+1=3+(2*s+2) by omega,travel]
  have z : orbit step 3 (x-1) = (3*x-1)/4 := by
    simp only [orbit,step]
    split_ifs <;> omega
  rw [z]

/-- This exclusion applies to any member near the verified floor,
even when the value at the end of its initial rise is enormous. -/
theorem Verified.run_end (v : Verified H) (f : ¬ReachesOne step x)
    (e : x+1 = 2^(s+1)*q) (o : q%2=1) (l : x ≤ 2*H) :
    (3^(s+1)*q)%4=3 := by
  have a : (3^(s+1)*q)%2=1 := by
    rw [Nat.mul_mod,o,Nat.pow_mod]; simp
  by_contra! b
  have p := half_partner e o (by omega)
  have z : 3 ≤ x := by
    have no : x ≠ 1 := fun h => f ⟨0,h⟩
    rw [pow_succ',Nat.mul_assoc] at e
    omega
  have g := v ((x-1)/2) (by omega) (by omega)
  obtain ⟨j,k⟩ := remains g (2*(s+1))
  exact f ⟨2*(s+1)+1+j,by rw [travel,p,k]⟩

theorem least_run_end (h : LeastMiss x) (e : x+1 = 2^(s+1)*q) (o : q%2=1) :
    (3^(s+1)*q)%4=3 ∧ orbit step (2*(s+1)) x % 4 = 2 := by
  have a := (least_verified h).run_end h.miss e o (by omega)
  refine ⟨a,?_⟩
  have b := (neighbors e).1
  rw [pow_succ',Nat.mul_assoc] at a
  rw [show 2*(s+1)=2*s+2 by omega,travel]
  simp only [orbit,step]
  split_ifs <;> omega

end ConjectureLab.Collatz.Returns
