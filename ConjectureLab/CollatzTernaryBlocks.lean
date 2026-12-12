module

public import ConjectureLab.CollatzInverseLabels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
public import ConjectureLab.CollatzEscape
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Elementary arithmetic of ternary digit blocks

The sum over the m digits immediately above a fixed prefix of k low
digits is unchanged by shifting the starting representative or by
reading the digits with a step prime to three.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Routing
open Finset

noncomputable section

variable {k l m a : ℕ} {f g : ℕ → ℝ}

/-- Dependence on at most the first k ternary digits, least significant first. -/
def Local (k : ℕ) (f : ℕ → ℝ) : Prop := ∀ x i, f (x + 3^k*i) = f x

theorem Local.weaken (hf : Local k f) (le : k ≤ l) : Local l f := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le le
  intro x i
  rw [pow_add,mul_assoc,hf]

theorem Local.congr (hf : Local k f) {x y : ℕ} (h : x ≡ y [MOD 3^k]) :
    f x = f y := by
  have red (u : ℕ) : f (u % 3^k) = f u := by
    simpa only [Nat.mod_add_div] using (hf (u % 3^k) (u/3^k)).symm
  exact (red x).symm.trans ((congrArg f h).trans (red y))

theorem Local.square (hf : Local k f) : Local k (fun x => (f x)^2) := by
  intro x i
  simp only [hf x]

theorem Local.sub (hf : Local k f) (hg : Local k g) :
    Local k (fun x => f x - g x) := by
  intro x i
  simp only [hf x,hg x]

theorem pow32 (m a : ℕ) : (3^m).Coprime (2^a) :=
  ((show Nat.Coprime 3 2 by decide).pow_left m).pow_right a

theorem permute (m a b : ℕ) (cop : (3^m).Coprime a) :
    (range (3^m)).image (fun i => (b+a*i) % 3^m) = range (3^m) := by
  have pos : 0 < (3:ℕ)^m := Nat.pow_pos (by decide)
  refine eq_of_subset_of_card_le ?_ ?_
  · intro _ hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    exact mem_range.mpr (Nat.mod_lt _ pos)
  · apply le_of_eq
    symm
    apply card_image_iff.mpr
    intro i hi j hj e
    have h : b+a*i ≡ b+a*j [MOD 3^m] := e
    exact (Nat.ModEq.cancel_left_of_coprime cop
      (Nat.ModEq.add_left_cancel (Nat.ModEq.refl b) h)).eq_of_lt_of_lt
        (mem_range.mp hi) (mem_range.mp hj)

theorem mod_solve (m a b : ℕ) (cop : (3^m).Coprime a) (c : ℕ) :
    ∃ i < 3^m, b + a*i ≡ c [MOD 3^m] := by
  have h := mem_range.mpr (Nat.mod_lt c (Nat.pow_pos (by decide : 0 < 3) : 0 < 3^m))
  rw [← permute m a b cop] at h
  obtain ⟨i,hi,eq⟩ := mem_image.mp h
  exact ⟨i,mem_range.mp hi,eq⟩

def cell (k m : ℕ) (f : ℕ → ℝ) (x : ℕ) : ℝ := ∑ j ∈ range (3^m), f (x+3^k*j)

theorem block_congr (hf : Local (k+m) f) (x : ℕ) {u v : ℕ}
    (h : u ≡ v [MOD 3^m]) : f (x+3^k*u) = f (x+3^k*v) := by
  apply hf.congr
  rw [pow_add]
  exact (h.mul_left' (3^k)).add_left _

theorem cell_perm (hf : Local (k+m) f) (x a b : ℕ) (cop : (3^m).Coprime a) :
    ∑ j ∈ range (3^m), f (x+3^k*(b+a*j)) = cell k m f x := by
  have h := permute m a b cop
  have inj := card_image_iff.mp (congrArg Finset.card h)
  unfold cell
  conv_rhs => rw [← h,sum_image inj]
  apply sum_congr rfl
  intro i _
  exact block_congr hf x (Nat.mod_modEq _ _).symm

theorem cell_local (hf : Local (k+m) f) : Local k (cell k m f) := by
  intro x i
  simpa only [mul_add,one_mul,add_assoc,cell] using
    cell_perm hf x 1 i (Nat.coprime_one_right _)

theorem cell_sum (hf : Local (k+m) f) (x : ℕ) :
    cell k m (fun y => cell k m f y / (3:ℝ)^m - f y) x = 0 := by
  rw [cell]
  simp only [sum_sub_distrib,cell_local hf x,sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  change (3:ℝ)^m*(cell k m f x / 3^m)-cell k m f x = 0
  exact sub_eq_zero.mpr (by field_simp)

end
end Routing
end ConjectureLab.Collatz
