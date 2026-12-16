module

public import ConjectureLab.CollatzSparseValleyCharge
public import ConjectureLab.CollatzDescentExamples
public import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# The small set of candidate residues at each binary length

Only children of a surviving residue can themselves survive.
This file identifies the list without repetitions and uses the
exact exponential bound for the number of survivors.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive

section
namespace Sieve

open Descent

variable {x y i j p z : ℕ}

def good (j x : ℕ) := decide (2^j ≤ 3^oddSteps j x)

def refineAt (j : ℕ) (xs : List ℕ) : List ℕ :=
  (xs ++ xs.map (fun x => 2^j+x)).filter (good (j+1))

def layer : ℕ → List ℕ
  | 0 => [0]
  | j+1 => refineAt j (layer j)

theorem good_iff : good j x = true ↔ 1 ≤ Peaks.slope j x := by
  rw [good,decide_eq_true_eq,Peaks.slope,InverseMass.gain,one_le_div (by positivity)]
  norm_cast

theorem shifted (x j : ℕ) : low j (2^j+x)=low j x := by
  simpa using low_lift j x 1

theorem layer_iff : x ∈ layer j ↔ x < 2^j ∧ 1 ≤ low j x := by
  induction j generalizing x with
  | zero => simp [layer]
  | succ j ih =>
    rw [layer,refineAt,List.mem_filter,List.mem_append,List.mem_map,good_iff,low_succ,le_min_iff]
    constructor
    · rintro ⟨hx|⟨y,hy,rfl⟩,s⟩
      · obtain ⟨lt,lo⟩ := ih.mp hx
        exact ⟨by rw [pow_succ]; omega,lo,s⟩
      obtain ⟨lt,lo⟩ := ih.mp hy
      exact ⟨by rw [pow_succ]; omega,by rwa [shifted],s⟩
    rintro ⟨lt,lo,s⟩
    refine ⟨?_,s⟩
    rcases lt_or_ge x (2^j) with low|high
    · exact .inl (ih.mpr ⟨low,lo⟩)
    obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le high
    rw [shifted] at lo
    rw [pow_succ] at lt
    exact .inr ⟨y,ih.mpr ⟨by omega,lo⟩,rfl⟩

theorem nodup (j : ℕ) : (layer j).Nodup := by
  induction j with
  | zero => simp [layer]
  | succ j ih =>
    rw [layer,refineAt]
    refine List.Nodup.filter _ (ih.append (ih.map (fun x y h => Nat.add_left_cancel h)) ?_)
    intro x a b
    have h := (layer_iff.mp a).1
    obtain ⟨y,_,eq⟩ := List.mem_map.mp b
    omega

theorem layer_set (j : ℕ) : (layer j).toFinset = pending j (2^j) := by
  ext x
  rw [List.mem_toFinset,layer_iff,pending,Finset.mem_filter,Finset.mem_range,
    ← stays_valley,stays_iff (Nat.le_add_right _ _),shifted]

theorem layer_count (j : ℕ) : ((layer j).length:ℝ) = Descent.count j := by
  rw [← List.toFinset_card_of_nodup (nodup j),layer_set,pending_card le_rfl]

theorem layer_le (j : ℕ) : ((layer j).length:ℝ) ≤ rate^j :=
  (layer_count j).trans_le (Descent.count_bound j)

def candidates : ℕ → List ℕ
  | 0 => []
  | j+1 => (layer j).map (fun x => 2^j+x) ++ candidates j

theorem candidate_iff : x ∈ candidates j ↔ ∃ i < j, ∃ y ∈ layer i, 2^i+y=x := by
  induction j with
  | zero => simp [candidates]
  | succ j ih =>
    rw [candidates,List.mem_append,List.mem_map,ih]
    constructor
    · rintro (h|⟨i,lt,h⟩)
      · exact ⟨j,Nat.lt_succ_self _,h⟩
      exact ⟨i,by omega,h⟩
    rintro ⟨i,lt,h⟩
    obtain le|rfl := Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt)
    · exact .inr ⟨i,le,h⟩
    exact .inl h

theorem total_le (j : ℕ) :
    ((candidates j).length:ℝ)*(rate-1) ≤ rate^j-1 := by
  induction j with
  | zero => simp [candidates]
  | succ j ih =>
    rw [candidates,List.length_append,List.length_map,Nat.cast_add,pow_succ]
    have r := mul_le_mul_of_nonneg_right (layer_le j) (sub_nonneg.mpr rate_gt.le)
    linarith only [ih,r]

end Sieve

variable {x p j : ℕ}

theorem Minimum.never_drops (e : Minimum x p) (i : ℕ) : x ≤ orbit shortcut i x := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases le_or_gt i p with le|gt
    · exact e.least i le
    have h := ih (i-p) (Nat.sub_lt (by omega) e.long)
    rw [show i=p+(i-p) by omega,shortcut_orbit_add,e.loop]
    exact h

theorem Minimum.candidate (e : Minimum x p) (small : x < 2^j) :
    x ∈ Sieve.candidates j := by
  let i := Nat.log 2 x
  have lo : 2^i ≤ x := Nat.pow_log_le_self 2 e.pos.ne'
  have hi : x < 2^(i+1) := Nat.lt_pow_succ_log_self (by decide : 1<2) x
  have low : 1 ≤ Descent.low i x := (Descent.stays_iff lo).mp
    (fun _ _ => e.never_drops _)
  have ij := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (lo.trans_lt small)
  rw [pow_succ] at hi
  have eq : 2^i+(x-2^i)=x := Nat.add_sub_of_le lo
  exact Sieve.candidate_iff.mpr ⟨i,ij,x-2^i,Sieve.layer_iff.mpr
    ⟨by omega,by rwa [← Sieve.shifted _ i,eq]⟩,eq⟩

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive
