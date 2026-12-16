module

public import ConjectureLab.CollatzFoldSpan
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.ModEq

/-!
# Decoding 45 positions with 53 labels

Most pivots see a rank of at least 652. Pivots 4 through 11 see
rank 641 and use an extra bit, the last odd input modulo four.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns.FoldCode

variable {M : ℕ} {k l : Fin 45} {Y T Z U : ℕ → ℕ}

/-- Labels 45 through 52 are the second copies of pivots 4 through 11. -/
def shortTag (k : Fin 45) (Y : ℕ → ℕ) : Fin 53 :=
  if h : 4 ≤ k.val ∧ k.val < 12 ∧ Y 44 % 4 = 3 then
    ⟨k.val+41,by omega⟩
  else
    ⟨k.val,by omega⟩

theorem short_pivot (e : shortTag k Y = shortTag l Z) : k = l := by
  have v := congrArg Fin.val e
  clear e
  apply Fin.ext
  unfold shortTag at v
  split at v <;> split at v <;> simp only at v <;> omega

private theorem odd_bit {y : ℕ} (a : y % 2 = 1) : y % 4 = 1 ∨ y % 4 = 3 := by
  have b : y % 4 % 2 = 1 := (Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4)).trans a
  have c := Nat.mod_lt y (by decide : 0 < 4)
  generalize y % 4 = t at b c ⊢
  omega

private theorem short_mod (r : Run Y T) (s : Run Z U)
    (w : 4 ≤ k.val ∧ k.val < 12) (e : shortTag k Y = shortTag k Z) :
    Y 44 % 4 = Z 44 % 4 := by
  have v := congrArg Fin.val e
  rcases odd_bit (r.odd 44) with y|y <;> rcases odd_bit (s.odd 44) with z|z <;>
    simp [shortTag,w.1,w.2,y,z] at v ⊢

private theorem fourth_gap (r : Run Y T) (s : Run Z U)
    (e : ∀ i ≤ 44, T i = U i) (g : Y 0 < Z 0) (m : Y 44 % 4 = Z 44 % 4) :
    Y 44 + 4*3^44 ≤ Z 44 := by
  obtain ⟨b,d⟩ := r.difference s e g 44 le_rfl
  have f : 4 ∣ Z 44-Y 44 := (Nat.modEq_iff_dvd' b.le).mp m
  have v := ((show Nat.Coprime 4 3 by decide).pow_right 44).mul_dvd_of_dvd_of_dvd f d
  have t := Nat.le_of_dvd (Nat.sub_pos_of_lt b) v
  exact (Nat.add_le_add_left t _).trans_eq (Nat.add_sub_of_le b.le)

private theorem forward (k : Fin 45) (i : ℕ) : phase k (k.val+i) = (389*i)%665 := by
  rw [phase,show 389*(k.val+i)+276*k.val = 389*i+665*k.val by omega,
    Nat.add_mul_mod_self_left]

private theorem high_rank (w : ¬(4 ≤ k.val ∧ k.val < 12)) :
    ∃ j < 45, 652 ≤ phase k j := by
  by_cases a : k.val < 4
  · refine ⟨k.val+41,by omega,?_⟩
    rw [forward]
    decide
  refine ⟨k.val-12,by omega,?_⟩
  rw [phase,show 389*(k.val-12)+276*k.val = 652+665*(k.val-8) by omega,
    Nat.add_mul_mod_self_left]

private theorem no_gap_two {x y t : ℕ} (pos : 0 < t) (m : M ≤ 140*t)
    (lo : x + 2*t ≤ y) (hi : 1000*y ≤ 1000*x + 14*M) : False := by omega

private theorem no_gap_four {x y t : ℕ} (pos : 0 < t) (m : M ≤ 140*t)
    (lo : x + 4*t ≤ y) (hi : 1000*y ≤ 1000*x + 26*M) : False := by omega

theorem short_unique (m : M ≤ 140*3^44) (r : Run Y T) (s : Run Z U)
    (h : ∀ t, 2^71 ≤ orbit step t (Y 0)) (g : ∀ t, 2^71 ≤ orbit step t (Z 0))
    (a : Pivot M 45 Y T k) (b : Pivot M 45 Z U k)
    (p : ∀ i < 45, Y i ≤ M) (q : ∀ i < 45, Z i ≤ M)
    (e : ∀ i < 45, tier M (Y i) = tier M (Z i))
    (tag : shortTag k Y = shortTag k Z) : ¬ Y 0 < Z 0 := by
  intro u
  have times : ∀ i ≤ 44, T i = U i := fun i l => a.times b r s e i (by omega)
  have pos : 0 < 3^44 := by decide
  by_cases w : 4 ≤ k.val ∧ k.val < 12
  · have l : k.val+29 < 45 := by omega
    have rank : phase k (k.val+29) = 641 := by rw [forward]
    have hi := r.folded_gap s h g (by decide) a b p q e (by decide : 44 < 45) l
      (d:=26) (by rw [rank]; push_cast; linarith only [pitch_bounds.2])
    have lo := fourth_gap r s times u (short_mod r s w tag)
    exact no_gap_four pos m lo hi
  obtain ⟨j,l,f⟩ := high_rank w
  have z : (652:ℝ) ≤ phase k j := by exact_mod_cast f
  have t := mul_le_mul_of_nonneg_right z (by linarith only [pitch_bounds.1] : 0 ≤ pitch)
  have hi := r.folded_gap s h g (by decide) a b p q e (by decide : 44 < 45) l
    (d:=14) (by push_cast; linarith only [pitch_bounds.2,t])
  have lo := r.endpoint_gap s times u
  exact no_gap_two pos m lo hi

/-- A pivot and, for eight pivots only, one extra bit suffice. -/
def shortLabels (m : M ≤ 140*3^44) : Labels M 45 53 where
  tag := shortTag
  pivot := short_pivot
  decode := by
    intro k Y T Z U r s h g a b p q e tag
    apply le_antisymm
    · exact le_of_not_gt (short_unique m s r g h b a q p (fun i l => (e i l).symm) tag.symm)
    exact le_of_not_gt (short_unique m r s h g a b p q e tag)

end ConjectureLab.Collatz.Returns.FoldCode
