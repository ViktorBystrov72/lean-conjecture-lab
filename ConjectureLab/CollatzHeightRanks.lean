module

public import ConjectureLab.CollatzHeightBlock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Charging a block with some large entries

Order the grid relative to its smallest index in the subset of inputs
at most M, using negated logarithms. The corresponding residues still
form a permutation of the entire block. Each omitted input pays at most
the ceiling of the chosen weight function.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns

noncomputable section
open Finset Real Periods

variable {Y : ℕ → ℕ} {x M k t : ℕ} {A B : ℝ}

def Weight (A B : ℝ) : Prop :=
  0 ≤ A ∧ 0 ≤ B ∧ ∃ F : ℕ → ℝ,
    665*A ≤ ∑ i ∈ range 665, F i ∧
    ∀ i < 665, F i ≤ B ∧ F i ≤ (9999/10000)^2*exp pitch^i

theorem full_weight : Weight (144/100) 2 := by
  refine ⟨by norm_num,by norm_num,fun i => (9999/10000)^2*exp pitch^i,?_,?_⟩
  · rw [← mul_sum]; exact positive_series
  intro i l
  have a : exp pitch^665 = 2 := by
    rw [← exp_nat_mul,show ((665:ℕ):ℝ)*pitch = log 2 by unfold pitch; push_cast; ring,
      exp_log (by norm_num)]
  have b := pow_le_pow_right₀ (one_le_exp_iff.mpr (show 0 ≤ pitch by
    linarith only [pitch_bounds.1])) l.le
  exact ⟨by linarith only [b,a],le_rfl⟩

private def points (i : ℕ) : ℕ := min 134000 (99900+104*i)

private def total : ℕ → ℕ
  | 0 => 0
  | i+1 => total i + points i

set_option maxRecDepth 4096 in
private theorem total_points : 665*125000 ≤ ∑ i ∈ range 665, points i := by
  have h (n : ℕ) : ∑ i ∈ range n, points i = total n := by
    induction n with
    | zero => simp [total]
    | succ n ih => rw [sum_range_succ,ih,total]
  rw [h]
  decide +kernel

theorem capped_weight : Weight (125/100) (134/100) := by
  refine ⟨by norm_num,by norm_num,fun i => (points i:ℝ)/100000,?_,?_⟩
  · simp only [div_eq_mul_inv,← sum_mul,← Nat.cast_sum]
    have a : ((665*125000:ℕ):ℝ) ≤ ↑(∑ i ∈ range 665, points i) :=
      Nat.cast_le.mpr total_points
    push_cast only [Nat.cast_mul,Nat.cast_ofNat] at a
    linarith only [a]
  intro i _
  have u : (points i:ℝ) ≤ 134000 := by exact_mod_cast min_le_left _ _
  have l : (points i:ℝ) ≤ 99900+104*(i:ℝ) := by exact_mod_cast min_le_right _ _
  have a := add_one_le_exp ((i:ℝ)*pitch)
  rw [exp_nat_mul] at a
  have b := mul_le_mul_of_nonneg_left pitch_bounds.1 (Nat.cast_nonneg (α:=ℝ) i)
  exact ⟨by linarith only [u],by linarith only [l,a,b,Nat.cast_nonneg (α:=ℝ) i]⟩

def visits (M x k : ℕ) :=
  ((range k).filter fun j => orbit step j x % 2 = 1 ∧ M < orbit step j x).card

theorem visits_add (M x i j : ℕ) :
    visits M x (i+j) = visits M x i + visits M (orbit step i x) j := by
  simp only [visits,card_filter,sum_range_add,travel i]

private theorem visits_bound
    (q : ∀ i < 665, ∃ j < k, ∃ s, counts j x = (s,i) ∧ Y i = orbit step j x ∧ Y i%2 = 1) :
    ((range 665).filter fun i => M < Y i).card ≤ visits M x k := by
  have a (i : ℕ) : ∃ j, i < 665 → j < k ∧ (counts j x).2 = i ∧
      Y i = orbit step j x ∧ Y i%2 = 1 := by
    by_cases b : i < 665
    · obtain ⟨j,l,s,c,e,o⟩ := q i b
      exact ⟨j,fun _ => ⟨l,by rw [c],e,o⟩⟩
    exact ⟨0,fun h => (b h).elim⟩
  choose J g using a
  apply card_le_card_of_injOn J
  · intro i hi
    obtain ⟨l,u⟩ := mem_filter.mp hi
    obtain ⟨v,_,e,o⟩ := g i (mem_range.mp l)
    exact mem_filter.mpr ⟨mem_range.mpr v,by rw [← e]; exact ⟨o,u⟩⟩
  intro i hi j hj e
  have f := (g i (mem_range.mp (mem_filter.mp hi).1)).2.1
  rw [e] at f
  exact f.symm.trans (g j (mem_range.mp (mem_filter.mp hj).1)).2.1

private theorem lower_ranks (g : Gridded (fun i => -log (Y i)))
    (p : 0 < M) (l : ∀ i < 665, 10000 ≤ Y i) :
    ∃ f : ℕ → ℕ, (∀ i < 665, f i < 665) ∧
      (∀ i < 665, Y i ≤ M → (9999/10000)^2 * exp pitch^(f i) ≤ 3*M*charge (Y i)) ∧
      ∀ G : ℕ → ℝ, ∑ i ∈ range 665, G (f i) = ∑ i ∈ range 665, G i := by
  let S := (range 665).filter fun i => Y i ≤ M
  by_cases b : S.Nonempty
  · obtain ⟨j,s,f,a,h,v⟩ := g.rankOn (filter_subset _ _) b
    refine ⟨f,fun i _ => a i,?_,v⟩
    intro i u d
    have z : 0 < Y j := by have := l j (mem_range.mp (mem_filter.mp s).1); omega
    have r := log_le_log (by positivity : (0:ℝ) < Y j) (Nat.cast_le.mpr (mem_filter.mp s).2)
    have t := h i (mem_filter.mpr ⟨mem_range.mpr u,d⟩)
    apply above (l i u) p
    linarith only [t,r]
  exact ⟨id,fun _ a => a,fun i u d => (b ⟨i,mem_filter.mpr ⟨mem_range.mpr u,d⟩⟩).elim,
    fun _ => rfl⟩

theorem High.weight_block (h : High (2^71) x k) (p : 0 < M) (c : counts k x = (t,665))
    (w : Weight A B) :
    665*A ≤ 3*M*(log (orbit step k x) - log x + gap t 665) + B*visits M x k := by
  obtain ⟨Y,q,e⟩ := h.inputs (by decide) c
  have l (i : ℕ) (a : i < 665) : 10000 ≤ Y i := by
    obtain ⟨j,u,_,_,r,_⟩ := q i a
    rw [r]
    exact (by decide : 10000 ≤ 2^71).trans (h j u.le)
  obtain ⟨f,a,b,z⟩ := lower_ranks (h.grid le_rfl q).neg p l
  obtain ⟨_,v,F,u,d⟩ := w
  have term (i : ℕ) (s : i ∈ range 665) :
      F (f i) ≤ 3*M*charge (Y i) + B*(if M < Y i then 1 else 0) := by
    have r := mem_range.mp s
    obtain ⟨m,n⟩ := d _ (a i r)
    split
    · rw [mul_one]
      exact m.trans (le_add_of_nonneg_left (mul_nonneg (by positivity) (charge_bounds (l i r)).1))
    rename_i t
    simpa using n.trans (b i r (le_of_not_gt t))
  have r := sum_le_sum term
  rw [z,sum_add_distrib,← mul_sum,← mul_sum,sum_boole] at r
  rw [e]
  exact (u.trans r).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (visits_bound q)) v))

end
end ConjectureLab.Collatz.Returns
