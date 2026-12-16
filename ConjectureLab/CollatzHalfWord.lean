module

public import ConjectureLab.CollatzHalfTurn

/-!
# A finite exponent word with cyclic odd inputs

This version only assumes the odd recurrence on one finite word and
its two counts. No infinite orbit or choice of continuation is supplied.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns.Half

open Finset

variable {Y T X E : ℕ → ℕ} {H n F : ℕ}

/-- Halvings before the next odd value cannot go below it. -/
theorem high_from_odd (r : Run Y T) (floor : ∀ i, H ≤ Y i) :
    ∀ j, H ≤ orbit step j (Y 0) := by
  have back (i k : ℕ) (u : H ≤ orbit step (i+k) (Y 0)) : H ≤ orbit step i (Y 0) := by
    induction k generalizing i with
    | zero => exact u
    | succ k ih =>
      by_cases o : orbit step i (Y 0) % 2 = 1
      · let j := (counts i (Y 0)).2
        obtain ⟨y,t⟩ := r.follow j
        have e := odd_count_injective o (by rw [y,r.odd]) (by rw [t])
        rw [e,y]
        exact floor j
      have next := ih (i+1) (by rw [show i+1+k = i+(k+1) by omega]; exact u)
      rw [travel] at next
      change H ≤ step (orbit step i (Y 0)) at next
      rw [step,ite_eq_left (by omega)] at next
      exact next.trans (Nat.div_le_self _ _)
  intro j
  apply back j (T j)
  rw [Nat.add_comm,(r.follow j).1]
  exact floor j

private theorem finite_six (hn : n = 68764022656) (hf : F = 108988397308)
    (odd : ∀ i < n+n, X i % 2 = 1)
    (floor : ∀ i < n+n, 2^71 ≤ X i)
    (edge : ∀ i < n+n, 3*X i+1 = 2^E i*X ((i+1)%(n+n)))
    (total : ∑ i ∈ range (n+n), E i = F+F+1) :
    6 ≤ (mismatches E n).card := by
  let q := n+n
  have pos : 0 < q := by unfold q; omega
  let Y := fun i => X (i%q)
  let T := fun i => ∑ j ∈ range i, E (j%q)
  have small (i : ℕ) : i%q < n+n := Nat.mod_lt _ pos
  have next (i : ℕ) : T (i+1) = T i + E (i%q) := sum_range_succ _ i
  have dig (i : ℕ) : digit T i = E (i%q) := by
    rw [digit,clock,next,Nat.add_sub_cancel_left]
  have o (i : ℕ) : Y i % 2 = 1 := odd _ (small i)
  have e (i : ℕ) : 3*Y i+1 = 2^(T (i+1)-T i)*Y (i+1) := by
    change 3*X (i%q)+1 = 2^digit T i*X ((i+1)%q)
    rw [dig,edge _ (small i)]
    have d : (i%q+1)%q = (i+1)%q := by rw [Nat.add_mod (i%q),Nat.mod_mod,← Nat.add_mod]
    rw [d]
  have r : Run Y T := by
    refine ⟨by simp [T],o,strictMono_nat_of_lt_succ fun i => ?_,e⟩
    by_contra! h
    have a := e i
    rw [Nat.sub_eq_zero_of_le h,pow_zero,one_mul] at a
    have := o i
    have := o (i+1)
    omega
  have y (i : ℕ) : Y (i+n+n) = Y i := by
    rw [Nat.add_assoc]
    exact congrArg X (Nat.add_mod_right i q)
  have lap : T q = F+F+1 := by
    apply Eq.trans _ total
    apply sum_congr rfl
    intro j l
    rw [Nat.mod_eq_of_lt (mem_range.mp l)]
  have times (i : ℕ) : T (i+n+n) = T i+(F+F+1) := by
    rw [Nat.add_assoc,Nat.add_comm i,← lap,Nat.add_comm (T i)]
    change T (q+i) = T q + T i
    simp only [T,sum_range_add,Nat.add_mod_left]
  have c : Circuit Y T n F := ⟨r,hn,hf,high_from_odd r (fun i => floor _ (small i)),y,times⟩
  have equal : mismatches E n = mismatches (digit T) n := by
    unfold mismatches
    apply filter_congr
    intro i l
    rw [dig,dig,Nat.mod_eq_of_lt (mem_range.mp l),Nat.mod_mod]
  rw [equal]
  exact c.six_mod

/-- A word of the stated length and total exponent satisfying the cyclic
odd recurrence above the floor differs from its half-turn in at least
six positions. Only indices strictly below the word length are used. -/
theorem word_six (odd : ∀ i < 137528045312, X i % 2 = 1)
    (floor : ∀ i < 137528045312, 2^71 ≤ X i)
    (edge : ∀ i < 137528045312, 3*X i+1 = 2^E i*X ((i+1)%137528045312))
    (total : ∑ i ∈ range 137528045312, E i = 217976794617) :
    6 ≤ (mismatches E 68764022656).card :=
  finite_six rfl rfl odd floor edge total

end ConjectureLab.Collatz.Returns.Half
