module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Merging coordinates in a weighted sum-zero frame

The coordinate at the omitted row is assigned the largest weight.
This makes its weight equal to the sum of all extended weights. On
merging coordinates by a partition, take the maximum weight in each
block and recenter on the surviving rows.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Frames

open Finset

noncomputable section

variable {ι : Type} {d k : ℕ}

structure Grouping (ι : Type) (d : ℕ) where
  idx : ι → Fin (d+1)
  onto : Function.Surjective idx

def Grouping.same (n : ℕ) : Grouping (Fin (n+1)) n := ⟨id,Function.surjective_id⟩

def Grouping.join (P : Grouping ι d) (R : Grouping (Fin (d+1)) k) :
    Grouping ι k := ⟨R.idx ∘ P.idx,R.onto.comp P.onto⟩

variable [Fintype ι]

def Grouping.fiber (P : Grouping ι d) (j : Fin (d+1)) : Finset ι :=
  univ.filter (fun i => P.idx i=j)

theorem Grouping.mem {P : Grouping ι d} {j : Fin (d+1)} {i : ι} :
    i ∈ P.fiber j ↔ P.idx i=j := by
  simp [Grouping.fiber]

theorem Grouping.inhabited (P : Grouping ι d) (j : Fin (d+1)) :
    (P.fiber j).Nonempty := by
  obtain ⟨i,hi⟩ := P.onto j
  exact ⟨i,mem.mpr hi⟩

structure Frame (ι : Type) [Fintype ι] where
  skip : ι
  w : ι → ℝ
  high : ∀ i, w i ≤ w skip
  total : (∑ i, w i) = w skip

abbrev Layout (ι : Type) [Fintype ι] := Fin 3 → Frame ι

def Normalized (L : Layout ι) : Prop :=
  ∀ a b : Fin 3 → ι, (∑ v, ((L v).w (a v) - (L v).w (b v))) ≤ 1

namespace Frame

variable (F : Frame ι) (P : Grouping ι d)

def peak (j : Fin (d+1)) : ℝ := (P.fiber j).sup' (P.inhabited j) F.w

theorem le_peak {i : ι} {j : Fin (d+1)} (h : P.idx i=j) :
    F.w i ≤ F.peak P j :=
  le_sup' _ (Grouping.mem.mpr h)

theorem witness (j : Fin (d+1)) : ∃ i, P.idx i=j ∧ F.peak P j=F.w i := by
  obtain ⟨i,hi,he⟩ := exists_mem_eq_sup' (P.inhabited j) F.w
  exact ⟨i,Grouping.mem.mp hi,he⟩

theorem peak_le (j : Fin (d+1)) : F.peak P j ≤ F.w F.skip := by
  obtain ⟨i,_,he⟩ := F.witness P j
  exact he.trans_le (F.high i)

theorem peak_skip : F.peak P (P.idx F.skip) = F.w F.skip :=
  le_antisymm (F.peak_le P _) (F.le_peak P rfl)

theorem representatives :
    ∃ s : Fin (d+1) → ι, Function.RightInverse s P.idx ∧ s (P.idx F.skip)=F.skip ∧
      ∀ j, F.peak P j=F.w (s j) := by
  have exists_pick (j : Fin (d+1)) :
      ∃ i, P.idx i=j ∧ (j=P.idx F.skip → i=F.skip) ∧ F.peak P j=F.w i := by
    by_cases hj : j=P.idx F.skip
    · subst j
      exact ⟨F.skip,rfl,fun _ => rfl,F.peak_skip P⟩
    obtain ⟨i,hi,e⟩ := F.witness P j
    exact ⟨i,hi,fun h => False.elim (hj h),e⟩
  choose s a b c using exists_pick
  exact ⟨s,a,b _ rfl,c⟩

def excess : ℝ := (∑ j, F.peak P j) - F.w F.skip

def shift : ℝ := F.excess P / d

theorem shift_mul (hd : 0 < d) : (d:ℝ) * F.shift P = F.excess P := by
  exact mul_div_cancel₀ _ (by exact_mod_cast hd.ne')

def merge (hd : 0 < d) : Frame (Fin (d+1)) where
  skip := P.idx F.skip
  w j := F.peak P j - F.shift P
  high j := by rw [F.peak_skip]; exact sub_le_sub_right (F.peak_le P j) _
  total := by
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,F.peak_skip,
      Nat.cast_add,Nat.cast_one,add_mul,one_mul,F.shift_mul P hd,excess]
    ring

theorem peak_merge (hd : 0 < d) (R : Grouping (Fin (d+1)) k) (j : Fin (k+1)) :
    (F.merge P hd).peak R j = F.peak (P.join R) j - F.shift P := by
  apply le_antisymm
  · obtain ⟨a,ha,e⟩ := (F.merge P hd).witness R j
    obtain ⟨i,hi,ei⟩ := F.witness P a
    rw [e]
    change F.peak P a - _ ≤ _
    rw [ei]
    exact sub_le_sub_right (F.le_peak _ (by change R.idx (P.idx i)=j; rwa [hi])) _
  obtain ⟨i,hi,e⟩ := F.witness (P.join R) j
  rw [e]
  exact (sub_le_sub_right (F.le_peak P (i:=i) rfl) (F.shift P)).trans
    ((F.merge P hd).le_peak R (i:=P.idx i) hi)

theorem excess_merge (hd : 0 < d) (R : Grouping (Fin (d+1)) k) :
    (F.merge P hd).excess R = F.excess (P.join R) - k * F.shift P := by
  unfold excess
  simp only [F.peak_merge P hd,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  change _ - (F.peak P (P.idx F.skip)-F.shift P) = _
  rw [F.peak_skip]
  ring

theorem same_zero (n : ℕ) (G : Frame (Fin (n+1))) :
    G.shift (Grouping.same n)=0 := by
  have peak_id (j : Fin (n+1)) : G.peak (Grouping.same n) j=G.w j := by
    obtain ⟨i,hi,e⟩ := G.witness (Grouping.same n) j
    change i=j at hi
    rwa [hi] at e
  simp only [shift,excess,peak_id,G.total,sub_self,zero_div]

end Frame

def reduce (L : Layout ι) (P : Grouping ι d) (hd : 0 < d) : Layout (Fin (d+1)) :=
  fun v => (L v).merge P hd

def cost (L : Layout ι) (P : Grouping ι d) := ∑ v, (L v).shift P

def gap (L : Layout ι) (P : Grouping ι d) := ∑ v, (L v).excess P

theorem gap_eq (L : Layout ι) (P : Grouping ι d) (hd : 0 < d) :
    gap L P = d * cost L P := by
  simp only [gap,cost,mul_sum,Frame.shift_mul _ _ hd]

theorem gap_reduce (L : Layout ι) (P : Grouping ι d) (hd : 0 < d)
    (R : Grouping (Fin (d+1)) k) :
    gap (reduce L P hd) R = gap L (P.join R) - k * cost L P := by
  simp only [gap,reduce,Frame.excess_merge,sum_sub_distrib,cost,mul_sum]

theorem Normalized.reduce {L : Layout ι} (h : Normalized L) (P : Grouping ι d)
    (hd : 0 < d) : Normalized (Frames.reduce L P hd) := by
  intro a b
  choose s _ _ c using fun v => (L v).representatives P
  simpa only [Frames.reduce,Frame.merge,c,sub_sub_sub_cancel_right] using
    h (fun v => s v (a v)) (fun v => s v (b v))

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Frames
