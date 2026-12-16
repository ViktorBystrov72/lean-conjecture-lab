module

public import ConjectureLab.CollatzDigitCopies
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A transfer bound with an error proportional to occupancy of the test
-/

@[expose] public section
namespace ConjectureLab.Collatz.ClockLaw
open Finset Fusion Synchronization
open scoped Classical
noncomputable section

variable {p q y z a i j k R N P : ℕ} {A : Test}

def starts (A : Test) (N : ℕ) : Finset ℕ := accepted (fun _ => A) N

def spread (A : Test) (N k : ℕ) : Finset ℕ :=
  (starts A N ×ˢ range k).image fun z => z.1*k+z.2

theorem spread_card (A : Test) (N k : ℕ) :
    (spread A N k).card = (starts A N).card*k := by
  rw [spread,card_image_of_injOn,card_product,card_range]
  rintro ⟨a,i⟩ h ⟨b,j⟩ g e
  have l : i < k := mem_range.mp (mem_product.mp h).2
  have r : j < k := mem_range.mp (mem_product.mp g).2
  change a*k+i=b*k+j at e
  have t : a=b := by
    rcases lt_trichotomy a b with u | u | u
    · have p : (a+1)*k ≤ b*k := Nat.mul_le_mul_right _ u
      rw [Nat.add_mul,one_mul] at p
      omega
    · exact u
    have p : (b+1)*k ≤ a*k := Nat.mul_le_mul_right _ u
    rw [Nat.add_mul,one_mul] at p
    omega
  subst b
  exact Prod.ext rfl (show i=j by omega)

theorem mem_spread (t : 0 < k) :
    y ∈ spread A N k ↔ y < N*k ∧ event A (y/k+1) := by
  constructor
  · intro h
    obtain ⟨⟨a,i⟩,g,rfl⟩ := mem_image.mp h
    obtain ⟨s,r⟩ := mem_product.mp g
    obtain ⟨v,e⟩ := mem_filter.mp s
    have l : i < k := mem_range.mp r
    have u : a < N := mem_range.mp v
    have p : (a+1)*k ≤ N*k := Nat.mul_le_mul_right _ u
    rw [Nat.add_mul,one_mul] at p
    change a*k+i < N*k ∧ event A ((a*k+i)/k+1)
    have z : (a*k+i)/k = a := by
      have f := (Nat.le_div_iff_mul_le t).mpr (Nat.le_add_right (a*k) i)
      have w := (Nat.div_lt_iff_lt_mul t).mpr (show a*k+i < (a+1)*k by
        rw [add_mul,one_mul]; omega)
      omega
    rw [z]
    exact ⟨by omega,e⟩
  rintro ⟨h,e⟩
  have w := (Nat.div_lt_iff_lt_mul t).mpr h
  exact mem_image.mpr ⟨(y/k,y%k),mem_product.mpr
    ⟨mem_filter.mpr ⟨mem_range.mpr w,e⟩,mem_range.mpr (Nat.mod_lt _ t)⟩,Nat.div_add_mod' _ _⟩

theorem copies_transfer (w : Budget A P R) (N : ℕ) :
    (starts A N).card*3^odds P ≤
      (starts (shift A P (odds P)) N).card*2^P +
        12*R*(edges N).card*3^odds P := by
  choose F b h using w.cover
  let T (a j : ℕ) := (F (a+j+1)).filter (· ≤ P)
  let picks (a j : ℕ) := (T a j).biUnion fun p => blockPre a (copies P p)
  let pool (a : ℕ) := (range 2).biUnion (picks a)
  let W := spread (shift A P (odds P)) N (2^P)
  have e : spread A N (3^odds P) ⊆ W ∪ (edges N).biUnion pool := by
    intro y hy
    obtain ⟨l,r⟩ := (mem_spread (by positivity)).mp hy
    apply mem_union.mpr
    by_cases g : event (shift A P (odds P)) (y/2^P+1)
    · exact Or.inl ((mem_spread (by positivity)).mpr
        ⟨l.trans_le (Nat.mul_le_mul_left _ (odds_low P)),g⟩)
    obtain ⟨p,u,a,s,t,z⟩ := copy_exit l r g
    refine Or.inr (mem_biUnion.mpr ⟨a,s,?_⟩)
    rcases z with z | z
    · exact mem_biUnion.mpr ⟨0,mem_range.mpr (by decide),mem_biUnion.mpr
        ⟨p,mem_filter.mpr ⟨h _ p u z,u⟩,t⟩⟩
    exact mem_biUnion.mpr ⟨1,mem_range.mpr (by decide),mem_biUnion.mpr
      ⟨p,mem_filter.mpr ⟨h _ p u z,u⟩,t⟩⟩
  have c (a j : ℕ) : (picks a j).card ≤ R*(6*3^odds P) := by
    have v : (T a j).card ≤ R := (card_filter_le _ _).trans (b _)
    apply le_trans _ (Nat.mul_le_mul_right _ v)
    apply card_biUnion_le_card_mul
    intro p l
    have f := (copies_bounds (mem_filter.mp l).2).2
    rw [blockPre_card]
    omega
  have d (a : ℕ) : (pool a).card ≤ 2*(R*(6*3^odds P)) := by
    simpa using card_biUnion_le_card_mul (range 2) (picks a) (R*(6*3^odds P)) (fun j _ => c a j)
  have t := card_biUnion_le_card_mul (edges N) pool _ (fun a _ => d a)
  have f := ((card_le_card e).trans (card_union_le _ _)).trans (Nat.add_le_add_left t _)
  unfold W at f
  rw [spread_card,spread_card] at f
  exact f.trans_eq (by ring)

theorem count_starts (A : Test) (N : ℕ) : count A N = (starts A N).card :=
  sum_boole (fun i => event A (i+1)) (range N)

end
end ConjectureLab.Collatz.ClockLaw
