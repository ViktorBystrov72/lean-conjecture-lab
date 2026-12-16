module

public import ConjectureLab.CollatzDigitGrowth
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative failure of finite-state prediction on the basin of one
-/

@[expose] public section
namespace ConjectureLab.Collatz.Digit
open Finset Fusion
open scoped Classical
noncomputable section

variable {σ τ : Type*} {s : ℕ → σ} {c : σ}
variable {out : σ → τ} {g : ℕ → ℕ → τ} {b m C r u a e X Y : ℕ}

def errors (s : ℕ → σ) (out : σ → τ) (g : ℕ → ℕ → τ) (m X : ℕ) : Finset ℕ :=
  (Icc 1 X).filter fun y => ∃ t d, First t d y 1 ∧ out (s y) ≠ g (t%m) (d%m)

theorem errors_sub : errors s out g m X ⊆ basin X := by
  intro y h
  obtain ⟨f,t,d,p,_⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨f,t+d,p.2.1⟩

theorem errors_mono (h : X ≤ Y) : errors s out g m X ⊆ errors s out g m Y := by
  intro y p
  obtain ⟨v,f⟩ := mem_filter.mp p
  exact mem_filter.mpr ⟨Icc_subset_Icc le_rfl h v,f⟩

theorem wrong (ne : out c ≠ g r u) : hits s c m r u X ⊆ errors s out g m X := by
  intro y p
  obtain ⟨l,v,o,t,d,h,i,j⟩ := mem_hits.mp p
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨l,v⟩,t,d,h,by rwa [o,i,j]⟩

theorem basin_size (X : ℕ) : (basin X).card ≤ X := by
  have u : (basin X).card ≤ (Icc 1 X).card := card_le_card (filter_subset _ _)
  simpa [Nat.card_Icc] using u

theorem basin_full (h : CollatzConjecture) (X : ℕ) : (basin X).card = X := by
  apply le_antisymm (basin_size _)
  have u : Icc 1 X ⊆ basin X := by
    intro y p
    obtain ⟨a,b⟩ := mem_Icc.mp p
    exact mem_basin.mpr ⟨a,b,h _ a⟩
  simpa [Nat.card_Icc] using card_le_card u

/-- The dilation comparison yields a common subsequence on which every
prescribed pair has positive relative frequency. -/
theorem moderate (p : 0 < C) (N : ℕ) :
    ∃ X ≥ N, 0 < X ∧ (basin (C*X)).card ≤ 2*C*(basin X).card := by
  by_contra q
  let M := N+1
  have l : 0 < M := Nat.succ_pos _
  have lb (i : ℕ) : (2*C)^i ≤ (basin (C^i*M)).card := by
    induction i with
    | zero =>
      rw [pow_zero,pow_zero,one_mul]
      exact card_pos.mpr ⟨1,mem_basin.mpr ⟨by decide,l,0,rfl⟩⟩
    | succ i ih =>
      have a : M ≤ C^i*M := Nat.le_mul_of_pos_left _ (by positivity)
      have f : 2*C*(basin (C^i*M)).card < (basin (C*(C^i*M))).card :=
        lt_of_not_ge fun r => q ⟨_,Nat.le_trans (Nat.le_succ _) a,l.trans_le a,r⟩
      rw [pow_succ',pow_succ',mul_assoc C]
      exact (Nat.mul_le_mul_left _ ih).trans f.le
  have d := (lb M).trans (basin_size _)
  rw [mul_pow,mul_comm (2^M)] at d
  exact (Nat.not_lt_of_ge (Nat.le_of_mul_le_mul_left d (by positivity))) Nat.lt_two_pow_self

theorem Frequent.relative (p : Frequent s c m C) (h : 0 < C) (N : ℕ) :
    ∃ X ≥ N, 0 < X ∧ ∀ r < m, ∀ u < m,
      (basin X).card ≤ 2*C*(hits s c m r u X).card := by
  obtain ⟨X,a,l,f⟩ := moderate h N
  refine ⟨C*X,a.trans (Nat.le_mul_of_pos_left _ h),by positivity,?_⟩
  exact fun r hr u hu => f.trans (Nat.mul_le_mul_left _ (p r hr u hu X))

/-- The ordinary clock corresponds to g(t,d)=(t+d) mod m.
Both component clocks and arbitrary nonconstant joint readouts are allowed. -/
theorem Reader.frequent_errors [Finite σ] (p : Reader b s) (hb : 1 < b)
    (out : σ → τ) (g : ℕ → ℕ → τ)
    (hr : r < m) (hu : u < m) (ha : a < m) (he : e < m) (ne : g r u ≠ g a e) :
    ∃ C > 0, (∀ X, (basin X).card ≤ (errors s out g m (C*X)).card) ∧
      (∀ N, ∃ X ≥ N, 0 < X ∧ (basin X).card ≤ 2*C*(errors s out g m X).card) ∧
      (CollatzConjecture → ∀ X ≥ C, X ≤ 2*C*(errors s out g m X).card) := by
  obtain ⟨c,h⟩ := p.frequent hb
  obtain ⟨C,hC,f⟩ := h m (by omega)
  have k (X : ℕ) : (basin X).card ≤ (errors s out g m (C*X)).card := by
    by_cases j : out c = g r u
    · exact (f a ha e he _).trans (card_le_card (wrong (show out c ≠ g a e by rwa [j])))
    exact (f r hr u hu _).trans (card_le_card (wrong j))
  refine ⟨C,hC,k,?_,?_⟩
  · intro N
    obtain ⟨X,v,l,w⟩ := moderate hC N
    exact ⟨C*X,v.trans (Nat.le_mul_of_pos_left _ hC),by positivity,
      w.trans (Nat.mul_le_mul_left _ (k X))⟩
  intro all X hz
  have y := (k (X/C)).trans (card_le_card (errors_mono (Nat.mul_div_le X C)))
  rw [basin_full all] at y
  have t := Nat.mod_lt X hC
  have o := Nat.div_add_mod' X C
  have l : 1 ≤ X/C := (Nat.le_div_iff_mul_le hC).mpr (by simpa)
  have d : C ≤ (X/C)*C := Nat.le_mul_of_pos_left _ l
  rw [mul_comm (2*C),← mul_assoc, mul_right_comm]
  have r := Nat.mul_le_mul_right C y
  omega

end
end ConjectureLab.Collatz.Digit
