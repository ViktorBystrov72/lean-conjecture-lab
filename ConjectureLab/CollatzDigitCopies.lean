module

public import ConjectureLab.CollatzDigitPacking
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integer copies for a finite translation of the two clocks

At position p on a route of length P, one start has
2^p * 3^(odds P - odds p) copies. This realizes the rational change of
scale without any rounding error at the endpoints.
-/

@[expose] public section
namespace ConjectureLab.Collatz.ClockLaw
open Finset Fusion Synchronization
open scoped Classical
noncomputable section

variable {p q y z a i j k R N P : ℕ} {A : Test}

/-- A finite width counts the positions at which the same endpoint
could pass the translated test during a route of length P. -/
def Budget (A : Test) (P R : ℕ) : Prop :=
  ∀ t d : ℕ, ∃ F : Finset ℕ, F.card ≤ R ∧
    ∀ p ≤ P, A (t+p) (d+odds p) → p ∈ F

theorem Budget.cover (w : Budget A P R) (x : ℕ) :
    ∃ F : Finset ℕ, F.card ≤ R ∧ ∀ p ≤ P, hit A p x → p ∈ F := by
  by_cases g : ∃ t d, First t d x 1
  · obtain ⟨t,d,f⟩ := g
    obtain ⟨F,b,l⟩ := w t d
    refine ⟨F,b,?_⟩
    intro p u z
    apply l p u
    by_contra bad
    unfold hit at z
    rw [obs_of_first _ f,no (show ¬shift A p (odds p) t d from bad)] at z
    exact zero_ne_one z
  refine ⟨∅,by simp,?_⟩
  intro p _ z
  have e : ¬event (shift A p (odds p)) x := by
    rintro ⟨t,d,f,_⟩
    exact g ⟨t,d,f⟩
  unfold hit obs at z
  rw [no e] at z
  exact (zero_ne_one z).elim

def copies (P p : ℕ) : ℕ := 2^p * 3^(odds P-odds p)

theorem copies_pos (P p : ℕ) : 0 < copies P p := by unfold copies; positivity

theorem copies_first (P : ℕ) : copies P 0 = 3^odds P := by simp [copies,odds_zero]

theorem copies_last (P : ℕ) : copies P P = 2^P := by simp [copies]

theorem copies_bounds (u : p ≤ P) :
    3^odds P ≤ copies P p ∧ copies P p < 3*(3^odds P) := by
  have e := Nat.add_sub_of_le (odds_mono u)
  have f : 3^odds p * 3^(odds P-odds p) = 3^odds P := by rw [← pow_add,e]
  have l := Nat.mul_le_mul_right (3^(odds P-odds p)) (odds_low p)
  have r := Nat.mul_lt_mul_of_pos_right (odds_high p)
    (show 0 < 3^(odds P-odds p) by positivity)
  rw [f] at l
  rw [mul_assoc,f] at r
  exact ⟨l,r⟩

theorem copies_down (P y : ℕ) (e : odds (p+1) = odds p) :
    y / copies P (p+1) = y / copies P p / 2 := by
  rw [copies,copies,e,pow_succ,Nat.div_div_eq_div_mul,mul_right_comm]

theorem copies_up (u : p < P) (e : odds (p+1) = odds p+1) (y : ℕ) :
    y / copies P (p+1) / 3 = y / copies P p / 2 := by
  have b := odds_mono (show p+1 ≤ P from u)
  have f : copies P (p+1)*3 = copies P p*2 := by
    rw [copies,copies,pow_succ,mul_assoc,← pow_succ (3:ℕ),
      show odds P-odds (p+1)+1=odds P-odds p by omega,mul_right_comm]
  rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,f]

def blockPre (a k : ℕ) : Finset ℕ := Ico (a*k) ((a+2)*k)

theorem blockPre_card (a k : ℕ) : (blockPre a k).card = 2*k := by
  rw [blockPre,Nat.card_Ico,add_mul]
  omega

theorem in_blockPre (v : 0 < k) (l : a ≤ y/k) (r : y/k < a+2) :
    y ∈ blockPre a k :=
  mem_Ico.mpr ⟨(Nat.le_div_iff_mul_le v).mp l,(Nat.div_lt_iff_lt_mul v).mp r⟩

theorem copies_inside (u : p ≤ P) (b : y < N*3^odds P) :
    y / copies P p < N :=
  (Nat.div_lt_iff_lt_mul (copies_pos P p)).mpr
    (b.trans_le (Nat.mul_le_mul_left _ (copies_bounds u).1))

/-- Every copy either reaches the translated test at p=P, or it can be
charged to one of the edges below N at an intermediate position. -/
theorem copy_exit (b : y < N*3^odds P) (l : event A (y/3^odds P+1))
    (r : ¬event (shift A P (odds P)) (y/2^P+1)) :
    ∃ p ≤ P, ∃ a ∈ edges N, y ∈ blockPre a (copies P p) ∧
      (hit A p (a+1) ∨ hit A p (a+2)) := by
  let Z := fun i => y / copies P i
  by_contra bad
  have g (p : ℕ) (u : p ≤ P) : ¬∃ a, pays A p (Z p) a := by
    rintro ⟨a,d,v,k,e⟩
    have c : a < N := v.trans_lt (copies_inside u b)
    exact bad ⟨p,u,a,mem_filter.mpr ⟨mem_range.mpr c,d⟩,in_blockPre (copies_pos _ _) v k,e⟩
  have f (p : ℕ) (u : p ≤ P) : hit A p (Z p+1) := by
    induction p with
    | zero =>
      rw [hit,odds_zero,shift_zero]
      unfold Z
      rw [copies_first]
      exact yes l
    | succ p ih =>
      by_contra h
      have a := Nat.le_of_succ_le u
      exact (local_exit (ih a) h (copies_down P y) (fun e => copies_up u e y)).elim
        (g p a) (g (p+1) u)
  have z := f P le_rfl
  unfold hit obs Z at z
  rw [copies_last,no r] at z
  exact zero_ne_one z

end
end ConjectureLab.Collatz.ClockLaw
