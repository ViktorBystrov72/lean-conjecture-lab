module

public import ConjectureLab.CollatzQueryLimit
public import ConjectureLab.CollatzSlopeBlocks
import Mathlib.Tactic.Positivity

/-!
# The normalization is the exact mean over a ternary period
-/

@[expose] public section
namespace ConjectureLab.Collatz.Census

open Finset SlopeLaw Partners

variable {x y k d : ℕ}

theorem short_source (a : x ∈ fibre k d y) (l : y < 3^d) : x < 2^k := by
  have h := mem.mp a
  have b := Joint.lower_factor x k
  rw [h.1,h.2] at b
  have e := b.trans_lt (Nat.mul_lt_mul_of_pos_left l (by positivity : 0 < 2^k))
  exact lt_of_mul_lt_mul_right e (Nat.zero_le _)

theorem source_set (l : y < 3^d) (k : ℕ) :
    fibre k d y = (starts d k).filter fun x => orbit shortcut k x = y := by
  ext x
  rw [starts,mem_filter,mem_filter,mem_range]
  exact ⟨fun h => ⟨⟨short_source h l,(mem.mp h).2⟩,(mem.mp h).1⟩,
    fun h => mem.mpr ⟨h.2,h.1.2⟩⟩

theorem reduced (k d y : ℕ) :
    fibre k d y = (fibre k d (y%3^d)).image fun x => 2^k*(y/3^d)+x := by
  ext x
  rw [mem_image]
  constructor
  · intro w
    have a := mem.mp w
    obtain ⟨h,b,c⟩ := shortcut_digit_split k x
    rw [a.1,a.2] at b c
    exact ⟨x%2^k,mem.mpr ⟨b,h.trans a.2⟩,by rw [← c,Nat.div_add_mod]⟩
  rintro ⟨z,h,rfl⟩
  have a := mem.mp h
  rw [mem,Partners.Path,oddSteps_affine,orbit_shortcut_affine,a.1,a.2,Nat.div_add_mod]
  exact ⟨rfl,rfl⟩

theorem size_mod (k d y : ℕ) : size k d y = size k d (y%3^d) := by
  unfold size
  rw [reduced,card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)]

theorem full_sum (p : 0 < d) (k : ℕ) :
    ∑ y ∈ units d, size k d y = k.choose d := by
  have h : Set.MapsTo (orbit shortcut k) (starts d k) (units d) :=
    fun _ a => (mem_filter.mp (ends p a)).1
  rw [← starts_count,card_eq_sum_card_fiberwise h]
  apply sum_congr rfl
  intro y a
  rw [size,source_set (mem_range.mp (mem_filter.mp a).1)]

theorem unit_card (d : ℕ) : (units (d+1)).card = 2*3^d := by
  have e (i : ℕ) : ((units i).card:ℝ) = ∑ y ∈ range (3^i), baseRow y := by
    calc
      _ = ∑ _y ∈ units i, (1:ℝ) := by simp
      _ = _ := by simp only [units,sum_filter,ite_not,baseRow]
  induction d with
  | zero => decide +kernel
  | succ d ih =>
    have b : Row (d+1) baseRow := by
      clear ih
      induction d with
      | zero => exact base_row
      | succ d v => exact v.lift
    have h := (e (d+2)).trans b.triple
    rw [← e,ih] at h
    rw [pow_succ',← mul_assoc,mul_comm 2 3,mul_assoc]
    exact_mod_cast h

end ConjectureLab.Collatz.Census
