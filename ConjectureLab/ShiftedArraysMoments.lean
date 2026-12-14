module

public import ConjectureLab.ShiftedArraysOrbit
import Mathlib.Tactic.Ring

/-! # The first nonzero coefficient at infinity for OEIS A250351

The negative part of the column sequence is obtained by pairing two
explicit backward orbits. The proof works over the integers and never
assumes that the characteristic denominator is reduced.
-/

@[expose] public section
noncomputable section
namespace ConjectureLab.ShiftedArraysTable.Orbit
open Finset Matrix Window
open scoped Classical

variable {k : ℕ}

private def rear (p : V) (b : Bool) : V := fun s => p (s ++ [b])

private theorem split (k : ℕ) (p q : V) :
    bracket (k+1) p q =
      bracket k (branch p false) (rear q true) + bracket k (branch p true) (rear q false) := by
  unfold bracket
  rw [sum_states]
  simp only [vec, mirror_list, list_prepend, branch, rear, reflect,
    List.reverse_cons, List.map_append, List.map_cons, List.map_nil, Bool.not_false, Bool.not_true]

@[simp] private theorem zero_left (p : V) : bracket k 0 p = 0 := by simp [bracket, vec]
@[simp] private theorem zero_right (p : V) : bracket k p 0 = 0 := by simp [bracket, vec]

@[simp] private theorem neg_left (p q : V) : bracket k (-p) q = -bracket k p q := by
  simp [bracket, vec, sum_neg_distrib]

@[simp] private theorem neg_right (p q : V) : bracket k p (-q) = -bracket k p q := by
  simp [bracket, vec, sum_neg_distrib]

private theorem rear_pair {p : V} (hp : p [] = 0) (b : Bool) :
    rear (pair p) b = pair (rear p b) := by
  funext s
  match s with
  | [] => simp [rear, pair]
  | [a] => cases a <;> cases b <;> cases s <;> simp [rear, pair, hp]
  | a :: d :: s => cases a <;> cases d <;> rfl

private theorem rear_pairs {p : V} (hp : p [] = 0) (b : Bool) (j : ℕ) :
    rear (pair^[j] p) b = pair^[j] (rear p b) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have he : pair^[j] p [] = 0 := by
      cases j with
      | zero => exact hp
      | succ i => rw [Function.iterate_succ_apply']; rfl
    rw [Function.iterate_succ_apply', rear_pair he, ih, Function.iterate_succ_apply']

@[simp] private theorem iter_zero (j : ℕ) : pair^[j] (0 : V) = 0 := by
  have he : pair 0 = 0 := by
    funext s
    match s with
    | [] | [_] => simp [pair]
    | a :: b :: s => cases a <;> cases b <;> simp [pair]
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, he]

private theorem rear_singles (l : ℕ) (b : Bool) :
    rear (full^[l+1] empty) b = if b then 0 else full^[l] empty := by
  induction l with
  | zero =>
    funext s
    match s with
    | [] => cases b <;> rfl
    | d :: s => cases d <;> cases b <;> cases s <;> simp [rear, full, empty]
  | succ l ih =>
    have hn : full^[l+1] empty [] = 0 := by rw [Function.iterate_succ_apply']; rfl
    funext s
    rw [Function.iterate_succ_apply']
    match s with
    | [] => cases b <;> simp [rear, full, hn]
    | true :: s => cases b <;> cases s <;> simp [rear, Function.iterate_succ_apply', full]
    | false :: s =>
      change rear (full^[l+1] empty) b s = _
      rw [ih]
      cases b <;> simp [Function.iterate_succ_apply', full]

private theorem rear_even (j l : ℕ) (b : Bool) :
    rear (even j (l+1)) b = if b then 0 else even j l := by
  have hn : full^[l+1] empty [] = 0 := by rw [Function.iterate_succ_apply']; rfl
  rw [even, rear_pairs hn, rear_singles]
  cases b <;> simp [even]

private theorem rear_two (j : ℕ) :
    rear (even (j+1) 0) true = -even j 1 ∧
    rear (even (j+1) 0) false = pair^[j] (right empty) := by
  have ht : rear (pair empty) true = -full empty := by
    funext s
    match s with
    | [] | [false] | [true] => rfl
    | a :: b :: s => cases a <;> cases b <;> cases s <;> simp [rear, pair, full, empty]
  have hf : rear (pair empty) false = right empty := by
    funext s
    match s with
    | [] | [false] | [true] => rfl
    | a :: b :: s => cases a <;> cases b <;> cases s <;> simp [rear, pair, right, empty]
  have he := sub_iter pair_sub j 0 (full empty)
  rw [iter_zero, zero_sub, zero_sub] at he
  have hp : pair empty [] = 0 := rfl
  rw [even, Function.iterate_succ_apply, Function.iterate_zero_apply,
    rear_pairs hp, rear_pairs hp, ht, hf, ← he]
  exact ⟨rfl, rfl⟩

private theorem branch_left_true (p : V) : branch (left p) true = -p := rfl

private theorem shorten (k j l : ℕ) (p : V) :
    bracket (k+1) p (even j (l+1)) = bracket k (branch p true) (even j l) := by
  rw [split, rear_even, rear_even]
  simp

private theorem first_full (k : ℕ) (p q : V) :
    bracket (k+1) (full p) q = bracket k p (rear q true) := by
  rw [split, show branch (full p) true = 0 by rfl, zero_left, add_zero]
  rfl

private theorem enclosed (k j : ℕ) (p : V) :
    bracket (k+2) (pair p) (even (j+1) 0) = 2 * bracket k p (even j 0) := by
  have he : rear (right empty) true = empty := by
    funext s
    match s with
    | [] | [_] | _ :: _ :: _ => rfl
  have hn : right empty [] = 0 := rfl
  rw [split, branch_pair_false, branch_pair_true, (rear_two j).1, (rear_two j).2,
    neg_right, shorten k j 0, show branch (left p) true = -p by rfl,
    neg_left, neg_neg, first_full, rear_pairs hn, he, two_mul]
  rfl

private theorem chain (j : ℕ) :
    bracket (2*j+1) (pair^[j] (right empty)) (even j 1) = (-1 : ℤ)^j := by
  induction j with
  | zero =>
    rw [shorten _ _ 0, pow_zero]
    simp [bracket, vec, even, branch, right, empty]
  | succ j ih =>
    rw [show 2*(j+1)+1 = 2*j+1+1+1 by omega, Function.iterate_succ_apply',
      shorten _ _ 0, branch_pair_true, first_full, (rear_two j).1, neg_right, ih,
      pow_succ, mul_neg_one]

private theorem loops (j : ℕ) :
    bracket (2*j+2) (pair^[j] (full (right empty))) (even (j+1) 0) = -(2 : ℤ)^j := by
  induction j with
  | zero =>
    rw [Function.iterate_zero_apply, first_full, (rear_two 0).1, neg_right, shorten 0 0 0]
    simp [bracket, vec, even, branch, right, empty]
  | succ j ih =>
    rw [show 2*(j+1)+2 = 2*j+2+2 by omega, Function.iterate_succ_apply',
      enclosed, ih, pow_succ, mul_neg, mul_comm]

private theorem even_first (j : ℕ) :
    bracket (2*j+2) (back (2*j+2) (2*j)) (back (2*j+2) (2*j+1)) = (-1 : ℤ)^(j+1) := by
  rw [back, back, ite_eq_left (show 2*j%2 = 0 by omega),
    ite_eq_right (show (2*j+1)%2 ≠ 0 by omega),
    show 2*j/2 = j by omega, show (2*j+1)/2 = j by omega,
    show 2*j+2-2*j = 2 by omega, show 2*j+2-(2*j+1)-1 = 0 by omega,
    symmetric, odd, shorten _ _ 1, branch_left_true,
    neg_left, Function.iterate_zero_apply, chain, pow_succ, mul_neg_one]

private theorem odd_first (j : ℕ) :
    bracket (2*j+3) (back (2*j+3) (2*j+1)) (back (2*j+3) (2*j+2)) = (2 : ℤ)^j := by
  rw [back, back, ite_eq_right (show (2*j+1)%2 ≠ 0 by omega),
    ite_eq_left (show (2*j+2)%2 = 0 by omega),
    show (2*j+1)/2 = j by omega, show (2*j+2)/2 = j+1 by omega,
    show 2*j+3-(2*j+1)-1 = 1 by omega, show 2*j+3-(2*j+2) = 1 by omega,
    odd, shorten _ _ 0, branch_left_true, neg_left,
    Function.iterate_one, loops, neg_neg]

theorem first_term (hk : 2 ≤ k) :
    bracket k (back k (k-2)) (back k (k-1)) =
      if k%2 = 0 then (-1 : ℤ)^(k/2) else (2 : ℤ)^((k-3)/2) := by
  split
  · obtain ⟨j, rfl⟩ : ∃ j, k = 2*j+2 := ⟨(k-2)/2, by omega⟩
    rw [show 2*j+2-2 = 2*j by omega, show 2*j+2-1 = 2*j+1 by omega,
      show (2*j+2)/2 = j+1 by omega, even_first]
  · obtain ⟨j, rfl⟩ : ∃ j, k = 2*j+3 := ⟨(k-3)/2, by omega⟩
    rw [show 2*j+3-2 = 2*j+1 by omega, show 2*j+3-1 = 2*j+2 by omega,
      show (2*j+3-3)/2 = j by omega, odd_first]

private theorem two_branch (j l : ℕ) :
    branch (branch (even j (l+1)) true) true = 0 := by
  cases j with
  | zero => rw [even, Function.iterate_zero_apply, Function.iterate_succ_apply']; rfl
  | succ j => rw [even, Function.iterate_succ_apply', branch_pair_true]; rfl

private theorem three_branch {j : ℕ} (hj : j < k) (hk : 3 ≤ k) :
    branch (branch (branch (back k j) true) true) true = 0 := by
  rw [back]
  split
  · obtain ⟨l, e⟩ : ∃ l, k-j = l+1 := ⟨k-j-1, by omega⟩
    rw [e, two_branch]
    rfl
  · have hn (p : V) (b : Bool) : branch (-p) b = -branch p b := rfl
    rw [odd, branch_left_true, hn, hn, neg_eq_zero]
    by_cases h : j/2 = 0
    · obtain ⟨l, e⟩ : ∃ l, k-j-1 = l+1 := ⟨k-j-2, by omega⟩
      rw [h, e, Function.iterate_zero_apply, Function.iterate_succ_apply']
      rfl
    · obtain ⟨a, e⟩ : ∃ a, j/2 = a+1 := ⟨j/2-1, by omega⟩
      rw [e, Function.iterate_succ_apply', branch_pair_true]
      rfl

private theorem vanishes {i j : ℕ} (hi : i+2 ≤ k) (he : i%2 = 0) (hj : j < k)
    (h : i+3 ≤ k ∨ j%2 = 0) :
    bracket k (back k i) (back k j) = 0 := by
  rw [back, ite_eq_left he, symmetric]
  rcases h with h | h
  · obtain ⟨m, hm⟩ : ∃ m, k-i = m+3 := ⟨k-i-3, by omega⟩
    generalize hq : back k j = q
    have hq' := three_branch hj (by omega)
    rw [hq] at hq'
    rw [hm]
    generalize i/2 = t
    obtain ⟨l, rfl⟩ : ∃ l, k = l+3 := ⟨k-3, by omega⟩
    rw [shorten, shorten, shorten, hq', zero_left]
  · rw [back, ite_eq_left h]
    obtain ⟨m, hm⟩ : ∃ m, k-i = m+2 := ⟨k-i-2, by omega⟩
    obtain ⟨n, hn⟩ : ∃ n, k-j = n+1 := ⟨k-j-1, by omega⟩
    rw [hm, hn]
    obtain ⟨l, rfl⟩ : ∃ l, k = l+2 := ⟨k-2, by omega⟩
    rw [shorten, shorten, two_branch, zero_left]

private theorem vec_back_zero (k : ℕ) :
    vec k (back k 0) = Pi.single (start k) 1 := by
  have e (l : ℕ) (s : State l) :
      vec l (full^[l] empty) s = if s = start l then 1 else 0 := by
    induction l with
    | zero => simp [vec, empty, Subsingleton.elim s (start 0)]
    | succ l ih =>
      obtain ⟨b, t, rfl⟩ : ∃ b t, s = prepend b t := ⟨_, _, (Fin.cons_self_tail s).symm⟩
      have h : prepend b t = start (l+1) ↔ b = false ∧ t = start l := by
        constructor
        · intro hh
          exact ⟨by simpa [prepend, start] using congrFun hh 0,
            funext fun i => by simpa [prepend, start] using congrFun hh i.succ⟩
        · rintro ⟨rfl, rfl⟩
          funext i
          cases i using Fin.cases <;> simp [prepend, start]
      rw [vec, list_prepend, Function.iterate_succ_apply']
      simp only [h]
      cases b
      · simpa [vec, full] using ih t
      · simp [full]
  funext s
  rw [back, ite_eq_left (by decide), even, Nat.sub_zero, show 0/2 = 0 by decide,
    Function.iterate_zero_apply, e, Pi.single_apply]

/-- Even before the first step, the full state vector belongs to the integral
image at the stabilization index. -/
theorem start_preimage (hk : 2 ≤ k) :
    ∃ q : State k → ℤ, Pi.single (start k) 1 = q ᵥ* transfer k ^ (k/2) := by
  obtain ⟨u, hu⟩ := stable_back hk
  have h : 0 < k := by omega
  refine ⟨vec k u ᵥ* transfer k ^ (k-2), ?_⟩
  rw [vecMul_vecMul, ← pow_add, Nat.add_comm, pow_add, ← vecMul_vecMul,
    ← vec_steps _ h, ← hu, ← vec_steps _ h, steps_back (by omega) le_rfl,
    Nat.sub_self, vec_back_zero]

private theorem start_bracket (p : V) : bracket k (back k 0) p = vec k p (finish k) := by
  rw [bracket, vec_back_zero]
  simp [Pi.single_apply, show mirror (start k) = finish k by rfl]

theorem count_bracket (n : ℕ) (hk : 0 < k) :
    bracket k (back k 0) (step^[n+k] (back k 0)) = (count n k : ℤ) := by
  rw [start_bracket, vec_steps _ hk, vec_back_zero, count_eq_transfer]
  simp

private theorem initial_full (l r : ℕ) (p : V) :
    ∃ q : V, step^[r] (full^[l+r] p) = full^[l] q := by
  induction r generalizing p with
  | zero => exact ⟨p, rfl⟩
  | succ r ih =>
    have h (v : V) : step (full v) = fill 2 v := by
      change fill 2 v + fill 1 0 = _
      rw [fill_zero, add_zero]
    rw [Function.iterate_succ_apply, ← Nat.add_assoc,
      Function.iterate_succ_apply' full, h, fill_singles]
    exact ih (fill 2 p)

private theorem initial_zero {r : ℕ} (h : r < k) :
    bracket k (back k 0) (step^[r] (back k 0)) = 0 := by
  obtain ⟨l, rfl⟩ : ∃ l, k = l+1+r := ⟨k-r-1, by omega⟩
  obtain ⟨p, he⟩ := initial_full (l+1) r empty
  rw [start_bracket, back, ite_eq_left (by decide), even, Nat.sub_zero, show 0/2 = 0 by decide,
    Function.iterate_zero_apply, he, Function.iterate_succ_apply', vec,
    show l+1+r = l+r+1 by omega, List.ofFn_succ]
  rfl

/-- Index 0 stands for length −3(k−1). -/
def moment (k r : ℕ) : ℤ :=
  bracket k (back k (k-2)) (step^[r] (back k (k-1)))

theorem moment_zero (hk : 2 ≤ k) : moment k 0 =
    if k%2 = 0 then (-1 : ℤ)^(k/2) else (2 : ℤ)^((k-3)/2) := first_term hk

private theorem moment_split (hk : 2 ≤ k) {i j r t : ℕ} (hi : i ≤ k-2) (hj : j ≤ k-1)
    (hr : r+i+j = t + (2*k-3)) :
    moment k r = bracket k (back k i) (step^[t] (back k j)) := by
  have he : r = (k-2-i) + (t + (k-1-j)) := by omega
  rw [moment, he, Function.iterate_add_apply, Function.iterate_add_apply,
    ← adjoint_pow _ _ (by omega), steps_back (by omega) (by omega),
    steps_back (by omega) (by omega), Nat.sub_sub_self hi, Nat.sub_sub_self hj]

theorem moment_vanish (hk : 2 ≤ k) {r : ℕ} (hr : 0 < r) (hr' : r < 3*(k-1)) :
    moment k r = 0 := by
  by_cases h : r ≤ 2*k-3
  · let q := 2*k-3-r
    let i := 2*((q-(k-2))/2)
    let j := q-i
    have hi : i ≤ k-2 := by unfold i q; omega
    have hj : j ≤ k-1 := by unfold j i q; omega
    rw [moment_split hk hi hj (t := 0) (by unfold j i q; omega), Function.iterate_zero_apply]
    apply vanishes (by omega) (by unfold i; omega) (by omega)
    unfold j i q
    omega
  · rw [moment_split hk (Nat.zero_le _) (Nat.zero_le _) (t := r-(2*k-3)) (by omega)]
    exact initial_zero (by omega)

theorem moment_count (hk : 2 ≤ k) (n : ℕ) :
    moment k (n+3*(k-1)) = (count n k : ℤ) := by
  rw [moment_split hk (Nat.zero_le _) (Nat.zero_le _) (t := n+k) (by omega)]
  exact count_bracket n (by omega)

private theorem orbit_certificate (hk : 2 ≤ k) :
    ∑ i ∈ range (3 * 2^(k-2) + 1),
      recurrenceCoeff k i • vec k (step^[i] (back k (k-2))) = 0 := by
  obtain ⟨q, hq⟩ := stable_back hk
  have h : 0 < k := by omega
  have he := congrArg (fun B => vec k q ᵥ* B) (stable_matrix hk le_rfl)
  rw [vecMul_sum, vecMul_zero] at he
  refine Eq.trans ?_ he
  refine sum_congr rfl fun i _ => ?_
  rw [vec_steps _ h, hq, vec_steps _ h, vecMul_vecMul, vecMul_smul,
    Nat.add_comm i (k/2), pow_add]

/-- The recurrence is valid all the way back to the first term at infinity. -/
theorem moment_recurrence (hk : 2 ≤ k) (n : ℕ) :
    ∑ i ∈ range (3 * 2^(k-2) + 1), recurrenceCoeff k i * moment k (n+i) = 0 := by
  have h (i : ℕ) :
      moment k (n+i) =
        bracket k (step^[i] (back k (k-2))) (step^[n] (back k (k-1))) := by
    rw [moment, Nat.add_comm, Function.iterate_add_apply, adjoint_pow _ _ (by omega)]
  simp only [h, bracket, mul_sum, ← mul_assoc]
  rw [sum_comm]
  refine sum_eq_zero fun s _ => ?_
  rw [← sum_mul]
  have e := congrFun (orbit_certificate hk) s
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e
  rw [e, zero_mul]

end ConjectureLab.ShiftedArraysTable.Orbit
