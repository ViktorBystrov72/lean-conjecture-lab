module

public import ConjectureLab.CollatzPositionSums
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# An exact coverage test independent of the prescribed residue

For a positive number of odd inputs, reaching every permitted
endpoint from any one fixed ternary class is equivalent to reaching
every such endpoint from every ternary class at the same precision.
A binary prefix of decisions fixes precisely this precision.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Positions
open Finset

noncomputable section

open Partners Frontier Savings

variable {d a t v k z b r c : ℕ}

/-- Every unit residue modulo 3^(a+d) occurs as a position sum. -/
def Cover (a d t : ℕ) : Prop :=
  ∀ w, ¬3 ∣ w → ∃ u, Pattern t d u ∧ u ≡ w [MOD 3^(a+d)]

theorem cover_iff (hd : 0 < d) (b : ℕ) :
    Cover a d t ↔ ∀ v, ¬3 ∣ v → ∃ y, Path t d y v ∧ y ≡ b [MOD 3^a] := by
  have dv : 3 ∣ 3^d*b := dvd_mul_of_dvd_left (dvd_pow_self _ hd.ne') _
  have m : 3 ∣ 3^(a+d) := dvd_pow_self _ (by omega)
  constructor
  · intro h v u
    obtain ⟨w,_,e⟩ := Routing.mod_solve (a+d) 1 (3^d*b) (by simp) (2^t*v)
    rw [one_mul] at e
    have g := mt (e.dvd_iff m).mp (scale_unit u t)
    obtain ⟨z,p,f⟩ := h w (by omega)
    exact path_iff.mpr ⟨_,p,(f.add_left _).trans e⟩
  · intro h w u
    obtain ⟨v,_,e⟩ := Routing.mod_solve (a+d) (2^t) 0 (Routing.pow32 _ _) (3^d*b+w)
    rw [zero_add] at e
    have unit : ¬3 ∣ v := by
      intro p
      have := (e.dvd_iff m).mp (dvd_mul_of_dvd_right p (2^t))
      omega
    obtain ⟨z,p,f⟩ := path_iff.mp (h v unit)
    exact ⟨z,p,Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) (f.trans e)⟩

theorem zero_precision (hd : 0 < d) : Cover 0 d t ↔ CoverAll d t := by
  rw [cover_iff hd 0]
  simp [CoverAll,Nat.ModEq,Nat.mod_one]

theorem binary_iff (hd : 0 < d) (hc : c < 2^r) :
    Cover (oddSteps r c) d t ↔
      ∀ v, ¬3 ∣ v → ∃ y, Path (r+t) (oddSteps r c+d) y v ∧ y%2^r=c := by
  rw [cover_iff hd (orbit shortcut r c)]
  constructor
  · intro h v u
    obtain ⟨x,p,e⟩ := h v u
    have small : orbit shortcut r c < 3^oddSteps r c := by
      simpa using shortcut_block_lt (s := r) (v := 1) (m := c) (by simpa)
    have q : x%3^oddSteps r c = orbit shortcut r c := Eq.trans e (Nat.mod_eq_of_lt small)
    have f := Nat.div_add_mod x (3^oddSteps r c)
    rw [q] at f
    have g : Path r (oddSteps r c) (2^r*(x/3^oddSteps r c)+c) x := by
      simp only [Path,orbit_shortcut_affine,oddSteps_affine,f,and_self]
    exact ⟨_,g.join p,(Nat.mul_add_mod _ _ _).trans (Nat.mod_eq_of_lt hc)⟩
  · intro h v u
    obtain ⟨y,p,l⟩ := h v u
    obtain ⟨q,e,_⟩ := shortcut_digit_split r y
    rw [l] at q
    rw [l,← q] at e
    have f := p.2
    rw [oddSteps_add,← q] at f
    refine ⟨orbit shortcut r y,⟨(shortcut_orbit_add _ _ _).symm.trans p.1,
      Nat.add_left_cancel f⟩,?_⟩
    rw [e]
    exact (Nat.mod_modEq _ _).symm

theorem all_odd (a : ℕ) : oddSteps a (2^a-1) = a := by
  let c := 2^a-1
  change oddSteps a c = a
  rcases Nat.eq_zero_or_pos a with rfl | l
  · rfl
  have p : 0 < c := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) l.ne')
  have run : 2^a ∣ c+1 := by rw [show c+1=2^a by unfold c; omega]
  have g := Nat.le_of_mul_le_mul_right (meeting_odd_run_lower run (x := c) rfl) p
  exact le_antisymm (oddSteps_le _ _)
    (le_of_not_gt fun e => g.not_gt (Nat.pow_lt_pow_right (by decide) e))

/-- The case of a single additional odd input. -/
theorem one_iff (a t : ℕ) : Cover a 1 t ↔ period a ≤ t := by
  let c := 2^a-1
  have hc : c < 2^a := by unfold c; have := Nat.two_pow_pos a; omega
  have h : oddSteps a c = a := all_odd a
  have q := (binary_iff (d := 1) (t := t) (by decide) hc).trans (bridge_iff hc t)
  rwa [h] at q

/-- In each fixed residue class two additional odd inputs suffice
in time O(3^(2a/3)). -/
theorem two_cover (h : ℕ) (l : a+2 ≤ 3*(h+1)) (b : 19*(3^(h+1))^2 ≤ t) :
    Cover a 2 t := by
  intro w u
  obtain ⟨i,j,p,q,e⟩ := two_powers h u
  rw [← pow_mul,mul_comm (h+1)] at e
  exact ⟨_,Pattern.two p (q.trans_le b),Nat.ModEq.of_dvd (Nat.pow_dvd_pow 3 l) e⟩

theorem Pattern.later {w s : ℕ} (p : Pattern t d w) (l : t ≤ s) : Pattern s d w := by
  cases p with
  | nil => exact .nil _
  | snoc q h => exact q.snoc (h.trans_le l)

theorem Cover.later {s : ℕ} (p : Cover a d t) (l : t ≤ s) :
    Cover a d s := by
  intro w u
  obtain ⟨_,q,h⟩ := p _ u
  exact ⟨_,q.later l,h⟩

theorem Cover.relax {j : ℕ} (p : Cover a d t) (l : j ≤ a) : Cover j d t := by
  intro w u
  obtain ⟨_,q,h⟩ := p _ u
  exact ⟨_,q,Nat.ModEq.of_dvd (Nat.pow_dvd_pow 3 (by omega : j+d ≤ a+d)) h⟩

/-- A path of a prescribed odd depth ending at a unit can be
attached to a cover if the joining state is prime to three. -/
theorem Cover.join {j s : ℕ} (p : Cover a d t) (hd : 0 < d) (h : Supply j s) :
    Cover a (d+j) (t+s) := by
  apply (cover_iff (by omega) 0).mpr
  intro v u
  obtain ⟨w,l,g⟩ := h v u
  obtain ⟨y,q,f⟩ := (cover_iff hd 0).mp p w l
  exact ⟨_,q.join g,f⟩

end
end Positions
end ConjectureLab.Collatz
