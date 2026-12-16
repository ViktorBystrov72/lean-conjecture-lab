module

public import ConjectureLab.CollatzDigitPacking
public import ConjectureLab.CollatzDigitSelection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Anti-concentration from adjacent synchronization alone

There is no Diophantine exponent in this bound. Tests of bounded width
include any one ordinary date, either component of the date, antichains,
and the inner boundary of an arbitrary lower set of clock pairs.
-/

@[expose] public section
namespace ConjectureLab.Collatz.ClockLaw
open Finset Real Synchronization
open scoped Classical
noncomputable section

variable {N y p q a j R h : ℕ} {A : ℕ → Test} {L : Test}

theorem edge_upper (x : 2^h ≤ N) :
    √((h:ℝ)+1)*(edges N).card ≤ 2^201*(N:ℝ) := by
  have y := (Nat.two_pow_pos h).trans_le x
  let t := Nat.log 2 N / 2
  have f := interval_upper (Nat.pow_log_le_self 2 y.ne')
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le (show t = _ from rfl)
    (by decide : 0 < 1) (by decide : 1+1 ≤ 2^1) 1
  have l := Nat.le_log_of_pow_le (by decide : 1 < 2) x
  have e : √((h:ℝ)+1) ≤ √((Nat.log 2 N:ℝ)+1) :=
    sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_right l 1)
  have c : ((edges N).card:ℝ) ≤ total 1 N (exception t 1) := by
    rw [edges,← sum_boole]
    apply sum_le_sum
    intro i _
    rw [Nat.add_comm 1 i]
    apply mark_mono
    rintro ⟨S,s⟩ w
    exact s (same_obs S (by omega) (by omega) (w.2 1 le_rfl))
  apply (mul_le_mul e c (by positivity) (by positivity)).trans
  simpa only [Nat.cast_one,mul_one] using f

theorem concentration (x : 2^h ≤ N) (w : Width A R) :
    √((h:ℝ)+1)*(accepted A N).card ≤ 12*(R:ℝ)*2^201*N := by
  have e : ((accepted A N).card:ℝ) ≤ 12*(R:ℝ)*(edges N).card := by
    exact_mod_cast packing w N
  apply (mul_le_mul_of_nonneg_left e (sqrt_nonneg _)).trans
  linarith only [mul_le_mul_of_nonneg_left (edge_upper x) (Nat.cast_nonneg (α:=ℝ) R)]

/-- A diameter criterion for the width condition. -/
theorem width_of_gap (g : ∀ a t d y z p q : ℕ,
    a ≤ y → y < 3*(a+2) → a ≤ z → z < 3*(a+2) → p+R ≤ q →
    A y (t+p) (d+odds p) → A z (t+q) (d+odds q) → False) : Width A R := by
  intro a t d
  let B (p : ℕ) := ∃ y, a ≤ y ∧ y < 3*(a+2) ∧ A y (t+p) (d+odds p)
  by_cases e : ∃ p, B p
  · let k := Nat.find e
    obtain ⟨y,l,r,w⟩ := Nat.find_spec e
    refine ⟨(range R).image (k+·),card_image_le.trans (card_range _).le,?_⟩
    intro z q u v h
    have m : k ≤ q := Nat.find_min' e ⟨z,u,v,h⟩
    have b : ¬k+R ≤ q := fun f => g a t d y z k q l r u v f w h
    exact mem_image.mpr ⟨q-k,mem_range.mpr (by omega),by omega⟩
  exact ⟨∅,by simp,fun y p l r w => (e ⟨p,y,l,r,w⟩).elim⟩

/-- Every antichain has this property. It allows vertical ties. -/
def Falling (L : Test) : Prop :=
  ∀ t d i j, t < i → d ≤ j → L t d → L i j → False

theorem Falling.width (f : Falling L) : Width (fun _ => L) 1 := by
  apply width_of_gap
  intro _ t d _ _ p q _ _ _ _ g
  exact f _ _ _ _ (by omega) (Nat.add_le_add_left (odds_mono (by omega)) d)

theorem time_width (u : ℕ) : Width (fun _ t d => t+d=u) 1 := by
  apply Falling.width
  intro t d i j f l
  dsimp
  omega

theorem division_width (u : ℕ) : Width (fun _ t _ => t=u) 1 := by
  apply Falling.width
  intro t d i j f _
  dsimp
  omega

theorem odds_add (p j : ℕ) : odds p + j ≤ odds (p+2*j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact (Nat.succ_le_succ ih).trans (odds_growth _)

theorem odd_width (u : ℕ) : Width (fun _ _ d => d=u) 2 := by
  apply width_of_gap
  intro _ _ d _ _ p q _ _ _ _ g
  have f := (odds_growth p).trans (odds_mono g)
  omega

theorem shell_width (l : Lower L) (a b : ℕ) :
    Width (fun _ t d => L t d ∧ ¬L (t+a) (d+b)) (max a (2*b)) := by
  apply width_of_gap
  rintro _ t d _ _ p q _ _ _ _ g ⟨_,e⟩ ⟨f,_⟩
  have y := (odds_add p b).trans (odds_mono (show p+2*b ≤ q by omega))
  apply e
  have z := l (t+p+a) (d+odds p+b) (q-(p+a)) (odds q-(odds p+b))
  rw [show t+p+a+(q-(p+a))=t+q by omega,
    show d+odds p+b+(odds q-(odds p+b))=d+odds q by omega] at z
  exact z f

end
end ConjectureLab.Collatz.ClockLaw
