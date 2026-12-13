module

public import ConjectureLab.CollatzProgressionRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Two positions at moduli five and seven

At modulus five the least common time is sixteen. At modulus
seven no finite time works with two odd inputs. Both claims
follow from finite certificates for the same weighted sums.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Progressions
open Finset

noncomputable section

open Positions Frontier Partners Savings

variable {M i k p t : ℕ}

theorem period_pow (h : 2^p ≡ 1 [MOD M]) (i : ℕ) : 2^i ≡ 2^(i%p) [MOD M] := by
  have w := (h.pow (i/p)).mul_left (2^(i%p))
  rwa [one_pow,mul_one,← pow_mul,← pow_add,Nat.mod_add_div] at w

theorem seven (t : ℕ) : ¬Routes 7 2 t := by
  have cert : ∀ j i : Fin 6, 2^i.val*(3+2^j.val)%63 ≠ 23 := by decide +kernel
  intro h
  have q : Spans 7 2 t :=
    (spans_iff (by decide) (by decide) 0).mpr (fun v u => h v u 0)
  obtain ⟨k,i,_,_,f⟩ := two_iff.mp (q 23 (by decide))
  have a := period_pow (by decide : 2^6 ≡ 1 [MOD 63]) i
  have b := period_pow (by decide : 2^6 ≡ 1 [MOD 63]) k
  exact cert ⟨k%6,Nat.mod_lt _ (by decide)⟩ ⟨i%6,Nat.mod_lt _ (by decide)⟩
    ((a.mul (b.add_left 3)).symm.trans f)

set_option maxHeartbeats 1800000 in
theorem five_cover : Spans 5 2 16 := by
  have cert : ∀ v : Fin 45, ¬3 ∣ v.val → ∃ i j : Fin 16, i.val < j.val ∧
      (3*2^i.val+2^j.val)%45=v.val := by decide +kernel
  intro v u
  have g : ¬3 ∣ v%45 := by omega
  obtain ⟨i,j,l,f⟩ := cert ⟨v%45,Nat.mod_lt _ (by decide)⟩ g
  exact ⟨_,Pattern.two l j.isLt,f⟩

theorem missing_residue : ¬∃ w, Pattern 15 2 w ∧ w ≡ 32 [MOD 45] := by
  have cert : ∀ k i : Fin 15, 0 < k.val → i.val+k.val < 15 →
      2^i.val*(3+2^k.val)%45 ≠ 32 := by decide +kernel
  intro h
  obtain ⟨k,i,l,p,f⟩ := two_iff.mp h
  exact cert ⟨k,by omega⟩ ⟨i,by omega⟩ l p f

theorem five_miss : ¬Spans 5 2 15 := fun h => missing_residue (h 32 (by decide))

theorem five : Sharp 5 2 16 := by
  refine ⟨five_cover.routes (by decide) (by decide),fun q => five_miss ?_⟩
  exact (spans_iff (by decide) (by decide) 0).mpr (fun v u => q v u 0)

theorem five_switch : ¬ToClass 5 3 2 1 94528 ∧ ToClass 5 3 2 1 422208 := by
  have a : Path 16 2 94528 13 := by unfold Path; decide +kernel
  have r : Read 2 94528 16 13 := ⟨image_of_path a,by decide⟩
  have b : Path 17 2 422208 29 := by unfold Path; decide +kernel
  have c : Path 16 2 206848 29 := by unfold Path; decide +kernel
  refine ⟨fun h => ?_,206848,by decide,by rw [image_of_path b,image_of_path c]; decide⟩
  obtain ⟨w,p,e⟩ := exact_path.mp ((read_iff r (by decide)).mp h).2
  have g : 3^2*3+32 ≡ 2^(16-1)*13 [MOD 5*3^2] := by decide
  exact missing_residue ⟨w,p,Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) (e.trans g.symm)⟩

theorem five_period (a b p : ℕ) (hk : 0<k) :
    Repeats 5 a b 2 k p ↔ 2^(16+k) ∣ p :=
  five.period (by decide) (by decide) hk a b p

theorem ten_period (p : ℕ) (hk : 0<k) :
    Repeats 10 0 0 2 k p ↔ 2^(16+k) ∣ p :=
  period (m := 5) (r := 1) (a := 0) (by decide) five (by decide) hk p

end
end Progressions
end ConjectureLab.Collatz
