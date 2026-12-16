module

public import ConjectureLab.CollatzSparseFrameLocal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Product obstruction for three-place integer points

The product of the real, 3-adic and 2-adic absolute values of a
nonzero integer is at least one. This rules out dimension one
and, in any dimension, identical omissions at every place.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Frames

open Finset Real

noncomputable section

attribute [local instance] primeFact

theorem three_place_nat (z : ℕ) (pos : 0 < z) :
    1 ≤ (z:ℝ) * localNorm three z * localNorm two z := by
  induction z using Nat.strong_induction_on with
  | ind z ih =>
    by_cases e : 2 ∣ z
    · obtain ⟨u,rfl⟩ := e
      have h := ih u (by omega) (by omega)
      have a : localNorm two 2=(2:ℝ)⁻¹ := by simpa [two] using local_self two
      rw [Nat.cast_mul,Nat.cast_ofNat,local_mul,local_mul,a,
        local_unit three (show Nat.Coprime 3 2 by decide)]
      convert h using 1
      ring
    by_cases f : 3 ∣ z
    · obtain ⟨u,rfl⟩ := f
      have h := ih u (by omega) (by omega)
      have a : localNorm three 3=(3:ℝ)⁻¹ := by simpa [three] using local_self three
      rw [Nat.cast_mul,Nat.cast_ofNat,local_mul,local_mul,a,
        local_unit two (show Nat.Coprime 2 3 by decide)]
      convert h using 1
      ring
    rw [local_unit three (Nat.prime_three.coprime_iff_not_dvd.mpr f),
      local_unit two (Nat.prime_two.coprime_iff_not_dvd.mpr e),mul_one,mul_one]
    exact_mod_cast (show 1 ≤ z from pos)

theorem three_place_int (z : ℤ) (nz : z ≠ 0) :
    1 ≤ |(z:ℝ)| * ‖(z : PadicAlgCl three.val)‖ * ‖(z : PadicAlgCl two.val)‖ := by
  have h := three_place_nat z.natAbs (Int.natAbs_pos.mpr nz)
  rw [Nat.cast_natAbs,Int.cast_abs] at h
  simpa only [localNorm,norm_natAbs] using h

theorem three_place_log (z : ℤ) (nz : z ≠ 0) :
    0 ≤ ∑ v, log (magnitude v z) := by
  have h := log_nonneg (three_place_int z nz)
  have u := mul_ne_zero_iff.mp (lt_of_lt_of_le zero_lt_one (three_place_int z nz)).ne'
  have q := mul_ne_zero_iff.mp u.1
  rw [log_mul u.1 u.2,log_mul q.1 q.2] at h
  rw [Fin.sum_univ_three]
  exact h

theorem magnitude_neg (v : Fin 3) (z : ℤ) : magnitude v (-z) = magnitude v z := by
  fin_cases v
  · change |((-z:ℤ):ℝ)|=|(z:ℝ)|
    rw [Int.cast_neg,abs_neg]
  · change ‖((-z:ℤ):PadicAlgCl three.val)‖=‖(z:PadicAlgCl three.val)‖
    rw [Int.cast_neg,norm_neg]
  change ‖((-z:ℤ):PadicAlgCl two.val)‖=‖(z:PadicAlgCl two.val)‖
  rw [Int.cast_neg,norm_neg]

variable {s δ : ℝ}

theorem no_line {L : Layout (Fin 2)} {x : Fin 2 → ℤ} (p : ProperSums x)
    (hs : 0 < s) (hδ : 0 < δ) (a : Tiny L x s δ) : False := by
  have alt (j : Fin 2) (v : Fin 3) : magnitude v (x j) = magnitude v (x 0) := by
    fin_cases j
    · rfl
    have eq := p.total
    rw [Fin.sum_univ_two] at eq
    have e : x 1= -x 0 := eq_neg_of_add_eq_zero_right eq
    exact (congrArg (magnitude v) e).trans (magnitude_neg v (x 0))
  have pick (F : Frame (Fin 2)) : ∃ j, j≠F.skip ∧ F.w j=0 := by
    have e := F.total
    rw [Fin.sum_univ_two] at e
    generalize h : F.skip=i at e ⊢
    fin_cases i
    · exact ⟨1,by decide,add_eq_left.mp (show F.w 0+F.w 1=F.w 0 from e)⟩
    exact ⟨0,by decide,add_eq_right.mp (show F.w 0+F.w 1=F.w 1 from e)⟩
  choose j hj ej using fun v => pick (L v)
  have b := a j hj
  simp only [alt,ej,sum_const_zero,zero_sub] at b
  exact (mul_neg_of_pos_of_neg hs (neg_lt_zero.mpr hδ)).not_ge
    ((three_place_log (x 0) (p.coord _)).trans b)

variable {ι : Type} [Fintype ι] [Nontrivial ι] {L : Layout ι} {x : ι → ℤ}

theorem Tiny.weight (a : Tiny L x s δ) (p : ProperSums x) (hs : 0 < s)
    {i : ι} (kept : ∀ v, i≠(L v).skip) : δ ≤ ∑ v, (L v).w i := by
  have h := (three_place_log (x i) (p.coord _)).trans (a (fun _ => i) kept)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h hs)

theorem Tiny.distinct (a : Tiny L x s δ) (p : ProperSums x) (hs : 0 < s)
    (hδ : 0 < δ) (b : ι) : ∃ v, b≠(L v).skip := by
  classical
  by_contra! common
  let I := univ.erase b
  have z : ∑ i ∈ I, ∑ v, (L v).w i = 0 := by
    rw [sum_comm]
    apply sum_eq_zero
    intro v _
    have eq := sum_erase_add _ (L v).w (mem_univ b)
    rw [(L v).total,← common v] at eq
    exact add_eq_right.mp eq
  obtain ⟨i,hi⟩ := exists_ne b
  have positive : 0 < ∑ j ∈ I, ∑ v, (L v).w j :=
    sum_pos (fun j hj => hδ.trans_le
      (a.weight p hs (fun v => fun e => (mem_erase.mp hj).1 (e.trans (common v).symm))))
      ⟨i,mem_erase.mpr ⟨hi,mem_univ _⟩⟩
  exact positive.ne' z

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Frames
