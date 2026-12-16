module

public import ConjectureLab.CollatzDigitCounts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preserving logarithmic times under the odd-part lift

The two caps concern ordinary steps and odd departures, respectively.
No positive-density input is assumed in this file.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Digit
open Finset Real Fusion Partners
open scoped Classical
noncomputable section

variable {A D : ℝ} {x y z i j t d : ℕ}

def Fast (A D : ℝ) (x : ℕ) : Prop :=
  ∃ t d, First t d x 1 ∧ (t:ℝ)+d ≤ A*log x ∧ (d:ℝ) ≤ D*log x

theorem Fast.reaches (q : Fast A D x) : ReachesOne step x := by
  obtain ⟨t,d,h,_⟩ := q
  exact ⟨_,h.2.1⟩

theorem least_pair (h : First t d x 1) (p : Path i j x 1) : t ≤ i ∧ d ≤ j := by
  have r : t+d ≤ i+j := by
    by_contra! g
    have f := h.2.2 _ g
    rw [← p.2,Periods.expand,p.1] at f
    exact lt_irrefl _ f
  have a := h.1.2
  have b := p.2
  rcases le_total t i with f | f
  · have := oddSteps_mono f x
    omega
  have := oddSteps_mono f x
  omega

theorem fast_of_path (hx : 0 < x) (p : Path t d x 1)
    (u : (t:ℝ)+d ≤ A*log x) (v : (d:ℝ) ≤ D*log x) : Fast A D x := by
  obtain ⟨i,j,q⟩ := first_of_reaches hx ((reachesOne_iff_shortcut _).mpr ⟨_,p.1⟩)
  obtain ⟨a,b⟩ := least_pair q p
  exact ⟨i,j,q,le_trans (by exact_mod_cast Nat.add_le_add a b) u,
    le_trans (by exact_mod_cast b) v⟩

private theorem odd_prefix (j : ℕ) (h : ¬2 ∣ x) :
    Path (j+1) 1 (2^j*x) (shortcut x) ∧ Path (j+3) 1 (2^j*(4*x+1)) (shortcut x) := by
  have o : (4*x+1)%2 ≠ 0 := by omega
  have v : x%2 ≠ 0 := by omega
  have w : shortcut (4*x+1) = 2^2*shortcut x := by
    simp only [shortcut,ite_eq_right o,ite_eq_right v,show 2^2=4 by rfl]
    omega
  have u : Path 1 1 x (shortcut x) := ⟨rfl,by simp [oddSteps,v]⟩
  have z : Path 1 1 (4*x+1) (2^2*shortcut x) := ⟨w,by simp [oddSteps,o]⟩
  exact ⟨u.pad j,(z.join (halves 2 _)).pad j⟩

private theorem after_odd (a : 1 < x) (q : Path t d (2^j*x) 1) : j+1 ≤ t := by
  by_contra! n
  obtain ⟨r,e⟩ := Nat.exists_eq_add_of_le (show t ≤ j by omega)
  have p := q.1
  rw [e,pow_add,mul_assoc,(halves _ _).1] at p
  exact (not_lt_of_ge p.le) (a.trans_le (Nat.le_mul_of_pos_left _ (by positivity)))

theorem Lift.fast (l : Lift x y) (h : 3 ∣ x) (q : Fast A D x)
    (ha : 1 < A*log 2) (hd : 0 ≤ D) : Fast A D y := by
  obtain ⟨j,a,e,rfl,rfl⟩ := l
  have w : ¬3 ∣ 2^j := fun g =>
    (show ¬3 ∣ 2 by decide) (Nat.prime_three.dvd_of_dvd_pow g)
  have o := ((Nat.prime_three.dvd_mul).mp h).resolve_left w
  have p : 1 < a := by omega
  obtain ⟨t,d,f,u,v⟩ := q
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (after_odd p f.1)
  obtain ⟨f₁,f₂⟩ := odd_prefix j e
  have g : Path (j+3+k) d (2^j*(4*a+1)) 1 := by
    obtain ⟨b,c⟩ := f.1
    rw [shortcut_orbit_add,f₁.1] at b
    rw [oddSteps_add,f₁.2,f₁.1] at c
    unfold Partners.Path
    rw [shortcut_orbit_add,oddSteps_add,f₂.2,f₂.1]
    exact ⟨b,c⟩
  have a₀ : 0 < A := pos_of_mul_pos_left (lt_trans zero_lt_one ha)
    (log_pos (by norm_num)).le
  have l₀ : 0 < a := by omega
  have d₀ : 4*(2^j*a) ≤ 2^j*(4*a+1) := by
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ (Nat.le_succ _)
  have z : (4:ℝ)*(2^j*a) ≤ ↑(2^j*(4*a+1):ℕ) := by exact_mod_cast d₀
  have b := log_le_log (by positivity) z
  rw [log_mul (by positivity) (by positivity),show (4:ℝ) = 2^2 by norm_num,
    log_pow] at b
  have b₁ : (2^j*a:ℕ) ≤ 2^j*(4*a+1) := Nat.mul_le_mul_left _ (by omega)
  apply fast_of_path (by positivity) g
  · push_cast at u b ⊢
    linarith only [u,mul_le_mul_of_nonneg_left b a₀.le,ha]
  exact v.trans (mul_le_mul_of_nonneg_left (log_le_log (by positivity)
    (by exact_mod_cast b₁)) hd)

def fast (A D : ℝ) (X : ℕ) := (basin X).filter (Fast A D)
def fastUnits (A D : ℝ) (X : ℕ) := (units X).filter (Fast A D)

theorem fast_bound (ha : 1 < A*log 2) (hd : 0 ≤ D) (X : ℕ) :
    (fast A D X).card ≤ 2*(fastUnits A D (5*X)).card := by
  let M := (fast A D X).filter fun x => 3 ∣ x
  have h (x : ℕ) (p : x ∈ M) : ∃ y ∈ fastUnits A D (5*X), Lift x y := by
    obtain ⟨v,w⟩ := mem_filter.mp p
    obtain ⟨u,q⟩ := mem_filter.mp v
    obtain ⟨y,b,l⟩ := lift_exists u w
    exact ⟨y,mem_filter.mpr ⟨b,l.fast w q ha hd⟩,l⟩
  choose! f hf e using h
  have g : M.card ≤ (fastUnits A D (5*X)).card :=
    card_le_card_of_injOn f hf (by
      intro x hx y hy eq
      apply lift_unique (e x hx)
      rw [eq]
      exact e y hy)
  have u : fast A D X ⊆ M ∪ fastUnits A D (5*X) := by
    intro x p
    by_cases d : 3 ∣ x
    · exact mem_union_left _ (mem_filter.mpr ⟨p,d⟩)
    obtain ⟨h,t⟩ := mem_filter.mp p
    obtain ⟨l,b,q⟩ := mem_basin.mp h
    exact mem_union_right _ (mem_filter.mpr
      ⟨mem_units.mpr ⟨mem_basin.mpr ⟨l,by omega,q⟩,d⟩,t⟩)
  have := (card_le_card u).trans (card_union_le _ _)
  omega

end
end ConjectureLab.Collatz.Digit
