module

public import ConjectureLab.CollatzSparseFrameProduct
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive semistable points obtained from a local height test

After grouping, the omitted archimedean and 3-adic coordinate is
still the unique negative coordinate. The 2-adic omission is
different. Every surviving coordinate is an integer. The number of
variables is between two and the initial dimension.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Frames

open Finset Real

noncomputable section

variable {d n m t : ℕ}

structure Point (L : Layout (Fin (d+1))) (x : Fin (d+1) → ℤ) (s δ : ℝ) : Prop where
  norm : Normalized L
  stable : Semistable L
  aligned : (L 0).skip=(L 1).skip
  split : (L 0).skip≠(L 2).skip
  proper : ProperSums x
  positive : ∀ i, i≠(L 0).skip → 0 < x i
  small : Tiny L x s δ

theorem positive_collect {z : Fin n → ℤ} (pos : ∀ i, 0 < z i)
    (P : Grouping (Fin (n+1)) d) {j : Fin (d+1)} (hj : j≠P.idx 0) :
    0 < P.collect (extend z) j := by
  apply sum_pos _ (P.inhabited j)
  intro i hi
  cases i using Fin.cases with
  | zero => exact False.elim (hj (Grouping.mem.mp hi).symm)
  | succ i => exact pos i

theorem collapse {w : Triple n} {z : Fin n → ℤ} {o : Fin n} {η : ℝ}
    (norm : RangeNormalized w) (small : Small o w t z) (pos : ∀ i, 0 < z i)
    (pt : 0 < log (parameter t)) (pe : 0 < η)
    (room : log (↑(n+1:ℕ):ℝ) ≤ log (parameter t)*(1/(8192*(n:ℝ))-η)) :
    ∃ d : ℕ, 2 ≤ d ∧ d ≤ n ∧ ∃ (L : Layout (Fin (d+1))) (x : Fin (d+1) → ℤ),
      Point L x (log (parameter t)) η := by
  obtain ⟨M,hm,h0,h1,_,old⟩ := present norm small
  obtain ⟨d,hd,le,P,cost,normL,st⟩ := quotient M (Nat.zero_lt_of_lt o.isLt) hm
  let L := reduce M P hd
  let x := P.collect (extend z)
  have p : ProperSums (extend z) :=
    proper (fun I ne => (sum_pos (fun i _ => pos i) ne).ne')
  have pp : ProperSums x := p.collect P
  have tiny : Tiny L x (log (parameter t)) η :=
    old.reduce pt.le hd cost p (by rw [Fintype.card_fin]; exact room)
  have h : 2 ≤ d := by
    by_contra! lt
    obtain rfl : d=1 := by omega
    exact no_line pp pt pe tiny
  have inst : Nontrivial (Fin (d+1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have a : (L 0).skip=P.idx 0 := congrArg P.idx h0
  have b : (L 0).skip=(L 1).skip := a.trans (congrArg P.idx h1).symm
  have ne : (L 0).skip≠(L 2).skip := by
    obtain ⟨v,hv⟩ := tiny.distinct pp pt pe (L 0).skip
    fin_cases v
    · exact False.elim (hv rfl)
    · exact False.elim (hv b)
    exact hv
  exact ⟨d,h,le,L,x,normL,st,b,ne,pp,fun i hi =>
    positive_collect pos P (by rwa [← a]),tiny⟩

theorem loss (pn : 0 < n) (le : n ≤ m) (long : 2^14*m^2 ≤ t) :
    log (↑(n+1:ℕ):ℝ) ≤ log (parameter t)*(1/(8192*(n:ℝ))-1/(16384*(m:ℝ))) := by
  have pm := pn.trans_le le
  have a := log_le_sub_one_of_pos (by positivity : (0:ℝ)<↑(n+1:ℕ))
  rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at a
  have lo : (n:ℝ)≤m := by exact_mod_cast le
  have h : (2:ℝ)^14*(m:ℝ)^2 ≤ t := by exact_mod_cast long
  have g := (log_parameter_bounds t).1
  have p : 0 ≤ log (parameter t) := (show (0:ℝ) ≤ 4*t by positivity).trans g
  have inv : 1/(8192*(m:ℝ)) ≤ 1/(8192*(n:ℝ)) :=
    one_div_le_one_div_of_le (by positivity) (by linarith only [lo])
  have iden : (1:ℝ)/(8192*(m:ℝ))-1/(16384*(m:ℝ))=1/(16384*(m:ℝ)) := by
    simp only [div_mul_eq_div_div]
    ring
  rw [Nat.cast_add,Nat.cast_one]
  apply (a.trans lo).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (sub_le_sub_right inv _) p)
  rw [iden,← mul_div_assoc,mul_one]
  exact (le_div_iff₀ (by positivity)).mpr (by linarith only [g,h,sq_nonneg (m:ℝ)])

theorem point {w : Triple n} {z : Fin n → ℤ} {o : Fin n} (le : n ≤ m)
    (long : 2^14*m^2 ≤ t) (norm : RangeNormalized w) (small : Small o w t z)
    (pos : ∀ i, 0 < z i) :
    ∃ d : ℕ, 2 ≤ d ∧ d ≤ n ∧ ∃ (L : Layout (Fin (d+1))) (x : Fin (d+1) → ℤ),
      Point L x (log (parameter t)) (1/(16384*(m:ℝ))) := by
  have pn := Nat.zero_lt_of_lt o.isLt
  have pm := pn.trans_le le
  have pt : 0 < t := lt_of_lt_of_le (by positivity) long
  exact collapse norm small pos (lt_of_lt_of_le (by positivity) (log_parameter_bounds t).1)
    (by positivity) (loss pn le long)

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Frames
