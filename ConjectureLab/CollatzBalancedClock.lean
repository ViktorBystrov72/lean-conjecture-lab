module

public import ConjectureLab.CollatzDiagonalSplit
public import ConjectureLab.CollatzResidueCeiling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A candidate delay from the base 4/3 and certificates at arbitrary cuts

The prediction uses only the start. A certificate can be checked in
independent pieces and gives a first visit on both clocks. There is no
assertion that every positive start meets the prediction.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Balanced

open Partners Positions Delays Diagonal

variable {x y t d i j a u w : ℕ}

theorem scale_bound (x : ℕ) :
    3^(3*Nat.clog 2 x)*x ≤ 4^(3*Nat.clog 2 x) := by
  have t := Nat.pow_le_pow_left (by decide : 2 * 3^3 ≤ 4^3) (Nat.clog 2 x)
  rw [mul_pow, ← pow_mul, ← pow_mul] at t
  rw [Nat.mul_comm]
  exact (Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide : 1 < 2) x)).trans t

theorem exists_scale (x : ℕ) : ∃ d : ℕ, 3^d*x ≤ 4^d :=
  ⟨_,scale_bound x⟩

/-- The least d such that x ≤ (4/3)^d. -/
noncomputable def forecast (x : ℕ) := Nat.find (exists_scale x)

theorem forecast_size (x : ℕ) : forecast x ≤ 3*Nat.clog 2 x :=
  Nat.find_min' (exists_scale x) (scale_bound x)

theorem forecast_le (x d : ℕ) : forecast x ≤ d ↔ 3^d*x ≤ 4^d := by
  refine ⟨fun h => ?_,fun e => Nat.find_min' (exists_scale x) e⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  have e : 3^forecast x*x ≤ 4^forecast x := Nat.find_spec (exists_scale x)
  rw [pow_add,pow_add,Nat.mul_right_comm]
  exact Nat.mul_le_mul e (Nat.pow_le_pow_left (by decide) _)

/-- An integer form of the two adjacent power comparisons. -/
theorem forecast_iff (p : 0 < x) :
    forecast x = d ↔ 3^d*x ≤ 4^d ∧ 3*4^d < 4*(3^d*x) := by
  constructor
  · intro h
    refine ⟨(forecast_le _ _).mp h.le,?_⟩
    cases d with
    | zero => simp only [pow_zero,one_mul,mul_one]; omega
    | succ d =>
      have a : 4^d < 3^d*x := lt_of_not_ge (fun l =>
        (show ¬forecast x ≤ d by omega) ((forecast_le _ _).mpr l))
      rw [pow_succ,pow_succ]
      linarith only [a]
  rintro ⟨l,u⟩
  have h := (forecast_le _ _).mpr l
  apply le_antisymm h
  by_contra! e
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have v := (forecast_le x j).mp (by omega)
  rw [pow_succ,pow_succ] at u
  rw [Nat.mul_right_comm (3^j) 3] at u
  omega

/-- A small offset leaves the final two shortcut slots even. -/
theorem finish_pattern (q : Pattern t d w) (l : 4*w < 2^t) :
    Pattern (t-2) d w := by
  cases q with
  | nil t => exact .nil _
  | @snoc k t a w b _ =>
    apply b.snoc
    by_contra! e
    have s := Nat.pow_le_pow_right (by decide : 0 < 2) (show t ≤ k+2 by omega)
    rw [pow_add] at s
    omega

theorem clock (p : 0 < x) (e : forecast x = d) (h : Path (2*d) d x 1) :
    Clock x (2*d) d := by
  obtain ⟨w,q,f⟩ := of_path h
  rw [mul_one] at f
  refine (clock_iff_sum p).mpr ⟨w,finish_pattern q ?_,f⟩
  have a := ((forecast_iff p).mp e).2
  rw [pow_mul] at f ⊢
  change 3^d*x+w = 4^d at f
  change 4*w < 4^d
  omega

theorem first (p : 0 < x) (e : forecast x = d) (h : Path (2*d) d x 1) :
    Arrival x (3*d) := by
  rw [show 3*d = 2*d+d by omega]
  exact (clock p e h).first.2

/-- The ordinary clock and the forecast also force the odd count. -/
theorem unique_count (p : 0 < x) (e : forecast x = d)
    (c : Clock x t u) (f : t+u = 3*d) : u = d := by
  obtain ⟨a,b⟩ := ResidueBounds.integer_window c
  obtain ⟨l,r⟩ := (forecast_iff p).mp e
  have pow : (2:ℕ)^(3*d) = 4^d*2^d := by
    rw [show 3*d=2*d+d by omega,pow_add,pow_mul,show (2:ℕ)^2=4 by decide]
  have s : x*6^u ≤ 2^(3*d) ∧ 2^(3*d) < 2*(x*6^u) := by
    rw [← f,pow_add,show (6:ℕ)=3*2 by decide,mul_pow,← mul_assoc,← mul_assoc]
    exact ⟨Nat.mul_le_mul_right _ a,Nat.mul_lt_mul_of_pos_right b (by positivity)⟩
  have g : x*6^d ≤ 2^(3*d) ∧ 3*2^(3*d) < 4*(x*6^d) := by
    rw [pow,show (6:ℕ)=3*2 by decide,mul_pow,← mul_assoc,Nat.mul_comm x,← mul_assoc,← mul_assoc]
    exact ⟨Nat.mul_le_mul_right _ l,Nat.mul_lt_mul_of_pos_right r (by positivity)⟩
  rcases lt_trichotomy u d with v|v|v
  · have b := Nat.mul_le_mul_left x (Nat.pow_le_pow_right (by decide : 0 < 6) v)
    rw [pow_succ,← mul_assoc] at b
    omega
  · exact v
  have b := Nat.mul_le_mul_left x (Nat.pow_le_pow_right (by decide : 0 < 6) v)
  rw [pow_succ,← mul_assoc] at b
  omega

theorem first_iff_path (p : 0 < x) :
    Arrival x (3*forecast x) ↔ Path (2*forecast x) (forecast x) x 1 := by
  refine ⟨fun h => ?_,first p rfl⟩
  obtain ⟨t,u,c,v⟩ := (first_iff p).mp h
  have b := unique_count p rfl c v.symm
  have a : t = 2*forecast x := by omega
  rw [← a,← b]
  exact c.path

/-- Endpoint read from the input and the index alone. -/
def read (x i : ℕ) := upper 3 4 x i

/-- A cut is checked using the two predicted endpoints, with no condition
on the intermediate values. -/
def Piece (x i a : ℕ) : Prop :=
  ∃ w, Pattern (2*a) a w ∧ 3^a*read x i+w = 4^a*read x (i+a)

theorem piece_iff :
    Piece x i a ↔ Path (2*a) a (read x i) (read x (i+a)) := by
  rw [Piece,path_exact,pow_mul,show (2:ℕ)^2=4 by decide]

/-- The pieces can have different lengths. The bound on lengths controls
only how many pairs of indices have to be examined. -/
inductive Cuts (x L : ℕ) : ℕ → Prop
  | start : Cuts x L 0
  | next {i a : ℕ} (prev : Cuts x L i) (lo : 0 < a) (hi : a ≤ L)
      (part : Piece x i a) : Cuts x L (i+a)

theorem Cuts.path {L : ℕ} (c : Cuts x L d) (p : 0 < x) :
    Path (2*d) d x (read x d) := by
  induction c with
  | start => simp [Partners.Path,read,upper_zero p,orbit,oddSteps]
  | next _ _ _ w ih =>
    rw [Nat.mul_add]
    exact ih.join (piece_iff.mp w)

theorem read_last (p : 0 < x) (e : forecast x = d) : read x d = 1 := by
  apply (upper_iff (by decide : 0 < 3) (by decide : 0 < 4) p).mpr
  rw [mul_one]
  exact ⟨(forecast_le x d).mp e.le,Nat.lt_add_of_pos_left (by positivity)⟩

theorem Cuts.certify {L : ℕ} (c : Cuts x L (forecast x)) (p : 0 < x) :
    Arrival x (3*forecast x) := by
  have h := c.path p
  rw [read_last p rfl] at h
  exact (first_iff_path p).mpr h

theorem full_cut_iff (p : 0 < x) :
    Cuts x (forecast x) (forecast x) ↔ Arrival x (3*forecast x) := by
  refine ⟨fun c => c.certify p,fun h => ?_⟩
  by_cases b : forecast x = 0
  · rw [b]
    exact .start
  have a : Piece x 0 (forecast x) := by
    rw [piece_iff,Nat.zero_add,read_last p rfl,show read x 0=x from upper_zero p 3 4]
    exact (first_iff_path p).mp h
  simpa only [Nat.zero_add] using Cuts.next (L:=forecast x) .start
    (Nat.pos_of_ne_zero b) le_rfl a

end ConjectureLab.Collatz.Balanced
