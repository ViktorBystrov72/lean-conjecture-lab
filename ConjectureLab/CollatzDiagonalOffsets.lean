module

public import ConjectureLab.CollatzDiagonalCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A finite criterion for the number of admissible corrections

It suffices to test the residue classes modulo 3^(a+1).
-/

@[expose] public section
namespace ConjectureLab.Collatz.Diagonal

open Partners Positions Delays Finset

variable {P S x y z j h k n m w a b c : ℕ}

noncomputable section

open scoped Classical

def offsets (b a y : ℕ) : Finset ℕ :=
  (range (2^b)).filter fun w =>
    Pattern b a w ∧ 3^a+w ≤ 2^b ∧
    w ≡ 2^b*y [MOD 3^a] ∧ ¬ w ≡ 2^b*y [MOD 3^(a+1)]

theorem mem_offsets :
    w ∈ offsets b a y ↔
    Pattern b a w ∧ 3^a+w ≤ 2^b ∧
    w ≡ 2^b*y [MOD 3^a] ∧ ¬ w ≡ 2^b*y [MOD 3^(a+1)] := by
  rw [offsets,mem_filter,mem_range]
  have : 0 < 3^a := by positivity
  exact ⟨And.right,fun v => ⟨by have := v.2.1; omega,v⟩⟩

theorem offsets_congr (h : y ≡ z [MOD 3^(a+1)]) :
    offsets b a y = offsets b a z := by
  have h' := h.mul_left (2^b)
  have l := Nat.ModEq.of_dvd (pow_dvd_pow 3 (Nat.le_succ a)) h'
  ext w
  rw [mem_offsets,mem_offsets]
  have e : w ≡ 2^b*y [MOD 3^a] ↔ w ≡ 2^b*z [MOD 3^a] :=
    ⟨fun g => g.trans l,fun g => g.trans l.symm⟩
  have f : w ≡ 2^b*y [MOD 3^(a+1)] ↔ w ≡ 2^b*z [MOD 3^(a+1)] :=
    ⟨fun g => g.trans h',fun g => g.trans h'.symm⟩
  rw [e,f]

def source (b a y w : ℕ) := (2^b*y-w) / 3^a

theorem source_eq (p : 0 < y) (v : w ∈ offsets b a y) :
    3^a*source b a y w + w = 2^b*y := by
  obtain ⟨_,r,u,_⟩ := mem_offsets.mp v
  have h : w ≤ 2^b*y := ((Nat.le_add_left w (3^a)).trans r).trans (Nat.le_mul_of_pos_right _ p)
  rw [source,Nat.mul_div_cancel' u.dvd',Nat.sub_add_cancel h]

theorem source_unit (p : 0 < y) (v : w ∈ offsets b a y) :
    source b a y w ∈ units (parents b a y) := by
  have e := source_eq p v
  obtain ⟨r,s,_,u⟩ := mem_offsets.mp v
  rw [units,mem_filter,mem_parents]
  refine ⟨⟨w,r,s,e⟩,fun f => u ?_⟩
  rw [← e, pow_succ]
  apply (Nat.modEq_iff_dvd' (Nat.le_add_left _ _)).mpr
  rw [Nat.add_sub_cancel]
  exact Nat.mul_dvd_mul_left _ f

theorem offset_count (p : 0 < y) :
    (offsets b a y).card = (units (parents b a y)).card := by
  refine card_bij (fun w _ => source b a y w) (fun _ v => source_unit p v) ?_ ?_
  · intro r hr s hs e
    have f := source_eq p hr
    rw [e] at f
    exact Nat.add_left_cancel (f.trans (source_eq p hs).symm)
  intro x hx
  rw [units,mem_filter,mem_parents] at hx
  obtain ⟨⟨w,r,s,e⟩,u⟩ := hx
  have h : w ≤ 2^b*y := by omega
  have eq : 2^b*y-w = 3^a*x := by omega
  refine ⟨w,mem_offsets.mpr ⟨r,s,?_,?_⟩,?_⟩
  · rw [Nat.modEq_iff_dvd' h,eq]
    exact dvd_mul_right _ _
  · rw [Nat.modEq_iff_dvd' h,eq,pow_succ,Nat.mul_dvd_mul_iff_left (by positivity)]
    exact u
  rw [source,eq,Nat.mul_div_cancel_left _ (by positivity)]

theorem finite_lower
    (v : ∀ y < 3^(a+1), ¬3 ∣ y → c ≤ (offsets b a y).card) (n : ℕ) :
    c^n ≤ (units (sources b a n)).card := by
  apply count_lower
  intro y u
  have p : 0 < y := by omega
  have e : y % 3^(a+1) ≡ y [MOD 3^(a+1)] := Nat.mod_mod _ _
  have f : 3 ∣ 3^(a+1) := dvd_pow_self _ (by omega)
  have l := v (y % 3^(a+1)) (Nat.mod_lt _ (by positivity)) (fun d => u ((e.dvd_iff f).mp d))
  rwa [offsets_congr e,offset_count p] at l

end
end ConjectureLab.Collatz.Diagonal
