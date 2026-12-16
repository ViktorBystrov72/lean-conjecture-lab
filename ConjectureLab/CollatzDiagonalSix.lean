module

public import ConjectureLab.CollatzDiagonalCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A six-bit criterion and the exact number of accepted inputs -/

@[expose] public section
namespace ConjectureLab.Collatz.Diagonal

open Partners Positions Delays Finset

variable {x y z j n w : ℕ}

theorem one_power (h : j < 6) : Pattern 6 1 (2^j) := by
  simpa only [mul_zero,zero_add] using (Pattern.nil j).snoc h

theorem pattern_six :
    Pattern 6 1 w ↔ w=1 ∨ w=2 ∨ w=4 ∨ w=8 ∨ w=16 ∨ w=32 := by
  constructor
  · intro p
    cases p with
    | @snoc k _ _ v q h =>
      cases q
      rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 by omega) with rfl|rfl|rfl|rfl|rfl|rfl <;>
        norm_num
  rintro (rfl|rfl|rfl|rfl|rfl|rfl)
  · exact one_power (by decide : 0<6)
  · exact one_power (by decide : 1<6)
  · exact one_power (by decide : 2<6)
  · exact one_power (by decide : 3<6)
  · exact one_power (by decide : 4<6)
  · exact one_power (by decide : 5<6)

theorem block_six :
    block 6 1 x y ↔
      3*x+1=64*y ∨ 3*x+2=64*y ∨ 3*x+4=64*y ∨ 3*x+8=64*y ∨
      3*x+16=64*y ∨ 3*x+32=64*y := by
  constructor
  · rintro ⟨w,p,_,e⟩
    rw [pattern_six] at p
    change 3*x+w=64*y at e
    omega
  rintro (h|h|h|h|h|h)
  · exact ⟨1,one_power (by decide : 0<6),by decide,h⟩
  · exact ⟨2,one_power (by decide : 1<6),by decide,h⟩
  · exact ⟨4,one_power (by decide : 2<6),by decide,h⟩
  · exact ⟨8,one_power (by decide : 3<6),by decide,h⟩
  · exact ⟨16,one_power (by decide : 4<6),by decide,h⟩
  · exact ⟨32,one_power (by decide : 5<6),by decide,h⟩

def mask (i : ℕ) := i=15 ∨ i=19 ∨ i=20 ∨ i=31 ∨ i=39 ∨ i=41

theorem mask_iff (h : j < 64) :
    admissible 6 1 (j+1) ↔ mask j := by
  unfold mask
  constructor
  · rintro ⟨w,p,_,e⟩
    rw [pattern_six] at p
    change 64 ∣ 3*(j+1)+w at e
    omega
  rintro (rfl|rfl|rfl|rfl|rfl|rfl)
  · exact ⟨16,one_power (by decide : 4<6),by decide,by decide⟩
  · exact ⟨4,one_power (by decide : 2<6),by decide,by decide⟩
  · exact ⟨1,one_power (by decide : 0<6),by decide,by decide⟩
  · exact ⟨32,one_power (by decide : 5<6),by decide,by decide⟩
  · exact ⟨8,one_power (by decide : 3<6),by decide,by decide⟩
  · exact ⟨2,one_power (by decide : 1<6),by decide,by decide⟩

def six (x n : ℕ) : Prop :=
  (∀ j < n, mask (((3^j*x-1)/64^j)%64)) ∧ 3*64^n < 3^n*x ∧ 3^n*x ≤ 4*64^n

theorem six_iff : six x n ↔ success 6 1 x n := by
  unfold six success test
  refine and_congr ?_ Iff.rfl
  exact forall_congr' fun j => forall_congr' fun _ =>
    (mask_iff (Nat.mod_lt _ (by decide : 0 < 64))).symm

theorem six_first (h : six x n) : Arrival x (7*n+2) := (six_iff.mp h).first

theorem six_level (h : six x n) (m : ℕ) :
    3^m*x ≤ 4*64^m ↔ n ≤ m := (six_iff.mp h).level_iff (by decide) m

theorem six_bound (h : six x n) : n ≤ 3 * Nat.clog 2 x := (six_iff.mp h).size (by decide)

theorem six_preimages_one (p : y%3=1) :
    parents 6 1 y = {(64*y-1)/3, (64*y-4)/3, (64*y-16)/3} := by
  ext x
  simp only [mem_parents,block_six,mem_insert,mem_singleton]
  omega

theorem six_preimages_two (p : y%3=2) :
    parents 6 1 y = {(64*y-2)/3, (64*y-8)/3, (64*y-32)/3} := by
  ext x
  simp only [mem_parents,block_six,mem_insert,mem_singleton]
  omega

theorem card_three {u v w : ℕ} (h : w < v) (g : v < u) :
    ({u,v,w} : Finset ℕ).card = 3 := by
  have hu : u ∉ ({v,w} : Finset ℕ) := by simp only [mem_insert,mem_singleton]; omega
  have hv : v ∉ ({w} : Finset ℕ) := by simp only [mem_singleton]; omega
  rw [card_insert_of_notMem hu,card_insert_of_notMem hv,card_singleton]

theorem card_two {u v w : ℕ} (h : w < v) (g : v < u)
    (m : u%3 ≠ v%3) (n : u%3 ≠ w%3) (k : v%3 ≠ w%3) :
    (units {u,v,w}).card = 2 := by
  have hu : u ∉ ({v,w} : Finset ℕ) := by simp only [mem_insert,mem_singleton]; omega
  have hv : v ∉ ({w} : Finset ℕ) := by simp only [mem_singleton]; omega
  rw [units,card_filter,sum_insert hu,sum_insert hv,sum_singleton]
  split_ifs <;> omega

theorem six_parents (p : ¬3 ∣ y) : (parents 6 1 y).card = 3 := by
  rcases (show y%3=1 ∨ y%3=2 by omega) with h|h
  · rw [six_preimages_one h]
    apply card_three <;> omega
  · rw [six_preimages_two h]
    apply card_three <;> omega

theorem six_units (p : ¬3 ∣ y) : (units (parents 6 1 y)).card = 2 := by
  rcases (show y%3=1 ∨ y%3=2 by omega) with h|h
  · rw [six_preimages_one h]
    apply card_two <;> omega
  · rw [six_preimages_two h]
    apply card_two <;> omega

theorem six_sources : x ∈ sources 6 1 n ↔ six x n := sources_iff.trans six_iff.symm

theorem six_count_units (n : ℕ) : (units (sources 6 1 n)).card = 2^n :=
  count_exact (by decide) (fun _ h => six_units h) n

theorem six_count (n : ℕ) : (sources 6 1 (n+1)).card = 3 * 2^n := by
  rw [count_all (by decide) (fun _ h => six_parents h),six_count_units,Nat.mul_comm]

end ConjectureLab.Collatz.Diagonal
