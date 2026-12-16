module

public import ConjectureLab.CollatzSparseFrameDisplay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-!
# Three separate local bounds for the quotient point

Only the archimedean place loses a cardinality factor. The two
finite places have exact inequalities from the ultrametric norm.
The witnesses have the original retained indices.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Frames

open Finset Real

noncomputable section

attribute [local instance] primeFact

variable {ι : Type} {x : ι → ℤ} {I : Finset ι}

theorem padic_sum (p : Nat.Primes) {M : ℝ} (pos : 0 ≤ M)
    (bound : ∀ i ∈ I, ‖(x i : PadicAlgCl p.val)‖ ≤ M) :
    ‖((∑ i ∈ I, x i : ℤ) : PadicAlgCl p.val)‖ ≤ M := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa
  | @insert i s hi ih =>
    rw [sum_insert hi,Int.cast_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
      (bound i (mem_insert_self _ _)) (ih fun j hj => bound j (mem_insert_of_mem hj)))

theorem padic_pick (p : Nat.Primes) (h : I.Nonempty) (nz : ∑ i ∈ I, x i ≠ 0) :
    ∃ j ∈ I, log ‖((∑ i ∈ I, x i : ℤ) : PadicAlgCl p.val)‖ ≤
      log ‖(x j : PadicAlgCl p.val)‖ := by
  obtain ⟨j,hj,top⟩ := exists_mem_eq_sup' h (fun i => ‖(x i : PadicAlgCl p.val)‖)
  refine ⟨j,hj,log_le_log (norm_pos_iff.mpr (by exact_mod_cast nz)) ?_⟩
  apply padic_sum p (norm_nonneg _)
  intro i hi
  rw [← top]
  exact le_sup' (fun k => ‖(x k : PadicAlgCl p.val)‖) hi

variable [Fintype ι] {d : ℕ}

theorem arch_pick (h : I.Nonempty) (nz : ∑ i ∈ I, x i ≠ 0) :
    ∃ j ∈ I, log |((∑ i ∈ I, x i : ℤ) : ℝ)| ≤
      log (Fintype.card ι) + log |(x j:ℝ)| := by
  obtain ⟨j,hj,top⟩ := exists_mem_eq_sup' h (fun i => |(x i:ℝ)|)
  have a : |((∑ i ∈ I, x i : ℤ) : ℝ)| ≤ (Fintype.card ι:ℝ) * |(x j:ℝ)| := by
    rw [Int.cast_sum]
    calc
      _ ≤ ∑ i ∈ I, |(x i:ℝ)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ I, |(x j:ℝ)| := by
        apply sum_le_sum
        intro i hi
        rw [← top]
        exact le_sup' (fun k => |(x k:ℝ)|) hi
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast I.card_le_univ) (abs_nonneg _)
  have pos : 0 < |((∑ i ∈ I, x i : ℤ) : ℝ)| := abs_pos.mpr (by exact_mod_cast nz)
  have nzp := mul_ne_zero_iff.mp (pos.trans_le a).ne'
  exact ⟨j,hj,(log_le_log pos a).trans_eq (log_mul nzp.1 nzp.2)⟩

theorem local_rows (P : Grouping ι d) (j : Fin 3 → Fin (d+1))
    (nz : ∀ k, P.collect x k ≠ 0) :
    ∃ i : Fin 3 → ι, (∀ v, P.idx (i v)=j v) ∧
      (∑ v, log (magnitude v (P.collect x (j v)))) ≤
      log (Fintype.card ι) + ∑ v, log (magnitude v (x (i v))) := by
  obtain ⟨a,ha,ea⟩ := arch_pick (x:=x) (P.inhabited (j 0)) (nz _)
  obtain ⟨b,hb,eb⟩ := padic_pick (x:=x) three (P.inhabited (j 1)) (nz _)
  obtain ⟨c,hc,ec⟩ := padic_pick (x:=x) two (P.inhabited (j 2)) (nz _)
  refine ⟨triple a b c,?_,?_⟩
  · intro v
    fin_cases v
    · exact Grouping.mem.mp ha
    · exact Grouping.mem.mp hb
    · exact Grouping.mem.mp hc
  rw [Fin.sum_univ_three,Fin.sum_univ_three,← add_assoc,← add_assoc]
  exact add_le_add (add_le_add ea eb) ec

theorem Tiny.reduce {L : Layout ι} {s δ η : ℝ} (small : Tiny L x s δ) (hs : 0 ≤ s)
    {P : Grouping ι d} (hd : 0 < d) (best : cost L P ≤ 0) (p : ProperSums x)
    (room : log (Fintype.card ι) ≤ s*(δ-η)) :
    Tiny (Frames.reduce L P hd) (P.collect x) s η := by
  have inst : Nontrivial (Fin (d+1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  intro j skip
  obtain ⟨i,e,u⟩ := local_rows P j (p.collect P).coord
  have a := small i (by
    intro v eq
    exact skip v ((e v).symm.trans (congrArg P.idx eq)))
  have b : (∑ v, (L v).w (i v)) ≤ ∑ v, (Frames.reduce L P hd v).w (j v) := by
    have h : (∑ v, (L v).w (i v)) ≤ ∑ v, (L v).peak P (j v) :=
      sum_le_sum fun v _ => (L v).le_peak P (e v)
    change _ ≤ ∑ v, ((L v).peak P (j v)-(L v).shift P)
    rw [sum_sub_distrib]
    unfold cost at best
    linarith only [h,best]
  linarith only [u,a,mul_le_mul_of_nonneg_left b hs,room]

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Frames
