module

public import ConjectureLab.CollatzHarmonicStable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The largest value in a row is a global maximum

A single finite block of odd targets suffices to maximize the
reciprocal normalized image over all positive starts. Starts
outside the binary block cannot beat the orbit from one.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace OddMass
open Finset

noncomputable section

open SlopeLaw InverseMass Partners Savings Filter

variable {x y z n m i j t d k r b u p : ℕ}

theorem one_mem (pd : 0 < d) : 1 ∈ block d := by
  have b := Nat.pow_lt_pow_right (by decide : 1 < 3) pd
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr b,by decide⟩,by decide⟩

theorem one_weight (d : ℕ) : weight d 1 = (3/4:ℝ)^d := by
  rw [weight_eq,show orbit grow d 1 = 2^(2*d) by simpa using grow_powers 0 d,
    Nat.cast_pow,Nat.cast_ofNat,pow_mul,div_pow]
  norm_num

theorem binary_weight (px : 0 < x) (pd : 0 < d) (l : x < 2^d) :
    ∃ y ∈ block d, weight d x ≤ best y d / y := by
  obtain ⟨t,y,r⟩ := read_exists px d
  have p := Frontier.path_to_odd px r.1 r.2
  have dt := p.2.ge.trans (oddSteps_le _ _)
  have b := shortcut_block_lt (show x < 2^t*1 by
    rw [mul_one]
    exact l.trans_le (Nat.pow_le_pow_right (by decide) dt))
  rw [p.1,p.2,mul_one] at b
  refine ⟨y,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr b,r.unit px pd⟩,r.2⟩,?_⟩
  rw [path_weight p]
  exact div_le_div_of_nonneg_right (gain_le p) (by positivity)

theorem global_weight (px : 0 < x) (pd : 0 < d) :
    ∃ y ∈ block d, weight d x ≤ best y d / y := by
  rcases lt_or_ge x (2^d) with l | l
  · exact binary_weight px pd l
  obtain ⟨y,h,b⟩ := binary_weight (by decide : 0 < 1) pd
    (one_lt_pow₀ (by decide) pd.ne')
  refine ⟨y,h,le_trans ((weight_le px _).trans ?_) b⟩
  rw [one_weight]
  have r : (2:ℝ)^d ≤ x := by exact_mod_cast l
  apply (one_div_le_one_div_of_le (by positivity) r).trans
  simpa only [div_pow,one_pow] using
    pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) ≤ 3/4) d

def peak (d : ℕ) : ℝ := ⨆ x : ℕ, weight d (x+1)

theorem peak_spec (pd : 0 < d) :
    ∃ y ∈ block d, peak d = best y d / y ∧ ∀ x : ℕ, 0 < x → weight d x ≤ peak d := by
  obtain ⟨y,h,m⟩ := exists_max_image (block d) (fun y => best y d / (y:ℝ)) ⟨1,one_mem pd⟩
  have f (x : ℕ) (p : 0 < x) : weight d x ≤ best y d / y := by
    obtain ⟨z,a,b⟩ := global_weight p pd
    exact b.trans (m z a)
  have e : peak d = best y d / y := by
    obtain ⟨x,a⟩ := chosen_exists h
    have g : BddAbove (Set.range fun z => weight d (z+1)) :=
      ⟨_,by rintro _ ⟨z,rfl⟩; exact f _ (Nat.succ_pos z)⟩
    refine le_antisymm (ciSup_le fun z => f _ (Nat.succ_pos z)) ?_
    rw [← a.weight_eq]
    simpa only [peak,Nat.sub_add_cancel a.leader.pos] using le_ciSup g (x-1)
  exact ⟨y,h,e,by rw [e]; exact f⟩

end
end OddMass
end ConjectureLab.Collatz
