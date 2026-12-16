module

public import ConjectureLab.CollatzReturnInputs
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.ModEq
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A grid for 665 consecutive odd inputs

The log heights are within a common narrow error of translates of
integer multiples of log(2)/665. The integers are distinct modulo
665. Measuring from an extremal grid index allows a geometric sum
in either direction, without assuming any distribution of parities.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns

noncomputable section
open Finset Real Periods

variable {x H k t d : ℕ} {L : ℕ → ℝ}

def pitch := log 2 / 665

def Gridded (L : ℕ → ℝ) : Prop :=
  ∃ Z : ℕ → ℤ,
    (∀ i < 665, ∀ j < 665, (665:ℤ) ∣ Z i - Z j → i = j) ∧
    ∀ i < 665, ∀ j < 665,
      ((Z i : ℝ) - Z j)*pitch ≤ L i - L j + 1/10000

private theorem drift :
    0 ≤ log 3 - 1054*pitch ∧
    665*(log 3 - 1054*pitch) + 665/(3*2^71) ≤ 1/10000 := by
  unfold pitch
  constructor <;> linarith only [log_two_gt_d9, log_two_lt_d9, log_three_gt_d9, log_three_lt_d9]

/-- Signed error for a specified division time. Fixing the grid origin
also allows two different orbits to be compared. -/
theorem High.index_bound (h : High (2^71) x k) (c : counts k x = (t,d)) (u : d < 665) :
    log x + (1054*(d:ℝ)-665*t)*pitch ≤ log (orbit step k x) ∧
    log (orbit step k x) ≤ log x + (1054*(d:ℝ)-665*t)*pitch + 1/10000 := by
  obtain ⟨a,b⟩ := h.cost (by decide) c
  have e : (d:ℝ) ≤ 665 := by exact_mod_cast u.le
  have l := mul_nonneg (Nat.cast_nonneg d) drift.1
  have r := mul_le_mul_of_nonneg_right e drift.1
  have z := drift.2
  push_cast at a b
  unfold gap at a b
  unfold pitch at *
  constructor <;> linarith only [a,b,l,r,z,e]

theorem High.grid {Y : ℕ → ℕ} (h : High H x k) (p : 2^71 ≤ H)
    (v : ∀ i < 665, ∃ j < k, ∃ s, counts j x = (s,i) ∧ Y i = orbit step j x ∧ Y i % 2 = 1) :
    Gridded (fun i => log (Y i)) := by
  have entry : ∀ i : ℕ, ∃ s : ℕ, i < 665 →
      log x + (1054*(i:ℝ)-665*s)*pitch ≤ log (Y i) ∧
      log (Y i) ≤ log x + (1054*(i:ℝ)-665*s)*pitch + 1/10000 := by
    intro i
    by_cases m : i < 665
    · obtain ⟨j,l,s,c,e,_⟩ := v i m
      have g : High (2^71) x j := fun a b => p.trans (h a (by omega))
      exact ⟨s,fun _ => by rw [e]; exact g.index_bound c m⟩
    exact ⟨0,fun z => (m z).elim⟩
  choose F b using entry
  let Z : ℕ → ℤ := fun i => 1054*(i:ℤ)-665*F i
  refine ⟨Z,?_,?_⟩
  · intro i u j w e
    have g : (665:ℤ) ∣ 1054*((i:ℤ)-j) := by
      obtain ⟨r,a⟩ := e
      refine ⟨r+F i-F j,?_⟩
      unfold Z at a
      linarith only [a]
    obtain ⟨q,r⟩ := Int.dvd_of_dvd_mul_right_of_gcd_one g (by decide)
    omega
  have est (i : ℕ) (u : i < 665) :
      log x + Z i*pitch ≤ log (Y i) ∧ log (Y i) ≤ log x + Z i*pitch + 1/10000 := by
    unfold Z
    push_cast
    exact b i u
  intro i u j w
  linarith only [(est i u).1,(est j w).2]

theorem Gridded.neg (h : Gridded L) : Gridded (fun i => -L i) := by
  obtain ⟨Z,f,g⟩ := h
  refine ⟨fun i => -Z i,?_,?_⟩
  · intro i u j w a
    exact (f j w i u (by simpa only [neg_sub_neg] using a)).symm
  intro i u j w
  push_cast
  linarith only [g j w i u]

/-- Order all residues relative to a minimum grid index on a given subset.
The actual difference can be larger than its residue by whole turns. -/
theorem Gridded.rankOn (h : Gridded L) {S : Finset ℕ} (u : S ⊆ range 665)
    (ne : S.Nonempty) :
    ∃ j ∈ S, ∃ f : ℕ → ℕ,
      (∀ i, f i < 665) ∧
      (∀ i ∈ S, (f i:ℝ)*pitch ≤ L i - L j + 1/10000) ∧
      ∀ g : ℕ → ℝ, ∑ i ∈ range 665, g (f i) = ∑ i ∈ range 665, g i := by
  obtain ⟨Z,f,g⟩ := h
  obtain ⟨j,s,a⟩ := exists_min_image S Z ne
  let R := fun i => ((Z i-Z j)%665).toNat
  have inj : Set.InjOn R ↑(range 665) := by
    intro i l t m e
    apply f i (mem_range.mp l) t (mem_range.mp m)
    have z : Z t - Z j ≡ Z i - Z j [ZMOD 665] := by
      change (Z t-Z j)%665 = (Z i-Z j)%665
      unfold R at e
      omega
    simpa using Int.modEq_iff_dvd.mp z
  have eq : (range 665).image R = range 665 := by
    apply eq_of_subset_of_card_le _ (card_image_of_injOn inj).ge
    intro i hi
    obtain ⟨r,_,rfl⟩ := mem_image.mp hi
    rw [mem_range]
    unfold R
    omega
  refine ⟨j,s,R,fun i => by unfold R; omega,?_,
    fun G => (sum_image (f:=G) inj).symm.trans (by rw [eq])⟩
  intro i b
  have v := a i b
  have r : (R i:ℝ) ≤ (Z i:ℝ)-Z j := by
    exact_mod_cast (show (R i:ℤ) ≤ Z i - Z j by unfold R; omega)
  have p : 0 ≤ pitch := div_nonneg (log_nonneg (by norm_num)) (by norm_num)
  exact (mul_le_mul_of_nonneg_right r p).trans (g i (mem_range.mp (u b)) j (mem_range.mp (u s)))

theorem Gridded.order (h : Gridded L) :
    ∃ j < 665, ∃ f : ℕ → ℕ,
      (∀ i < 665, (f i:ℝ)*pitch ≤ L i - L j + 1/10000) ∧
      ∀ g : ℕ → ℝ, ∑ i ∈ range 665, g (f i) = ∑ i ∈ range 665, g i := by
  obtain ⟨j,l,f,_,a,b⟩ := h.rankOn (S:=range 665) (by exact Subset.rfl) ⟨0,by simp⟩
  exact ⟨j,mem_range.mp l,f,fun i s => a i (mem_range.mpr s),b⟩

end
end ConjectureLab.Collatz.Returns
