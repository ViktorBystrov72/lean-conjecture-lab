module

public import ConjectureLab.CollatzOddBudgetLower
public import ConjectureLab.CollatzDyadicMinContinuation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Many different counters below one leading prefix

For Q=2^L-3, take Q(W+1)=1+2^(Lj)v and a positive multiple
a of the order of 3 modulo Q. The same W then supports 2^a inputs
on a prescribed path to (1+3^(a+j)v)/Q. The endpoint may vary with
a. A first arrival at that endpoint translates to every preimage.
-/

@[expose] public section
namespace ConjectureLab.Collatz.OddBudget

open Partners Delays LongGap

variable {x y z v r i j L a b g q W Q s u t d k w : ℕ}

theorem repeat_word (pl : 0 < L) (eq : Q+3=2^L)
    (h : Q*z = 2^(L*j)*v+1) :
    ∃ y, Path (L*j) j z y ∧ Q*y=3^j*v+1 := by
  have odd : Q%2=1 := by
    obtain ⟨n,e⟩ := Nat.exists_eq_succ_of_ne_zero pl.ne'
    rw [e,pow_succ'] at eq
    omega
  have cop : Nat.Coprime (2^L) Q := (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr odd)).pow_left _
  induction j generalizing v z with
  | zero => exact ⟨z,by simp [Partners.Path,orbit,oddSteps],by simpa using h⟩
  | succ j ih =>
    rw [Nat.mul_succ,add_comm (L*j),pow_add,mul_assoc] at h
    have u : Q*(3*z+1) = 2^L*(2^(L*j)*(3*v)+1) := by
      calc
        _ = 3*(Q*z)+Q := by ring
        _ = 3*(2^L*(2^(L*j)*v)+1)+Q := by rw [h]
        _ = 2^L*(2^(L*j)*(3*v))+(Q+3) := by ring
        _ = _ := by rw [eq,mul_add (2^L) _ 1,mul_one]
    have dv : 2^L ∣ Q*(3*z+1) := ⟨_,u⟩
    obtain ⟨b,p⟩ := cop.dvd_of_dvd_mul_left dv
    rw [p,mul_left_comm] at u
    obtain ⟨y,r,f⟩ := ih (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) u)
    refine ⟨y,?_,?_⟩
    · rw [Nat.mul_succ,add_comm (L*j),add_comm j 1]
      exact (DyadicMin.gap_path pl p).join r
    rw [f,pow_succ,mul_assoc]

theorem cell (p : Path k a x z) (small : 2*g < 3^a)
    (pos : 0 < g) (h : z+g = 3^a*(W+1)) :
    2^k*W < x ∧ x < 2^k*(W+1) := by
  have b := quarter_offset p
  have c := Nat.mul_lt_mul_of_pos_left small (Nat.two_pow_pos k)
  have l := congrArg (2^k*·) h
  rw [mul_left_comm (2^k) 2] at c
  rw [mul_add,mul_left_comm (2^k) (3^a),Nat.mul_succ,mul_add (3^a)] at l
  have f := Nat.mul_pos (Nat.two_pow_pos k) pos
  have r := Nat.mul_pos (by positivity : 0 < (3:ℕ)^a) (Nat.two_pow_pos k)
  have nz := Nat.two_pow_pos k
  rw [mul_comm (2^k) (3^a)] at c
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (show 3^a*(2^k*W)<3^a*x from ?_)
    omega
  apply Nat.lt_of_mul_lt_mul_left (show 3^a*x<3^a*(2^k*(W+1)) from ?_)
  rw [Nat.mul_succ,mul_add]
  omega

/-- The conditions are arithmetical. No assumption on the ultimate
orbit of the endpoint is required. -/
theorem family (pl : 3 ≤ L) (p : 0 < a) (kmin : 6*a ≤ k)
    (start : (2^L-3)*(W+1)=2^(L*j)*v+1)
    (period : (2^L-3)*g+1=3^a) :
    ∃ y, (2^L-3)*y=3^(a+j)*v+1 ∧
      ∃ S : Finset ℕ, S.card=2^a ∧ ∀ x ∈ S, ¬3 ∣ x ∧
      2^k*W < x ∧ x < 2^k*(W+1) ∧ Path (k+L*j) (a+j) x y := by
  let Q := 2^L-3
  let z := W+1+g*(2^(L*j)*v)
  have l : 5 ≤ Q := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) pl
    unfold Q
    omega
  have t : 0 < g := by
    have := Nat.pow_le_pow_right (by decide : 0 < 3) p
    by_contra! f
    rw [show g=0 by omega,mul_zero] at period
    omega
  have e : Q*z=2^(L*j)*(3^a*v)+1 := by
    change Q*(W+1+g*(2^(L*j)*v)) = _
    change Q*(W+1)=_ at start
    change Q*g+1=_ at period
    rw [mul_add,start,← mul_assoc,← period]
    ring
  have u : ¬3 ∣ z := by
    have f := dvd_pow_self 3 p.ne'
    have d := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left f v) (2^(L*j))
    intro bad
    have := dvd_mul_of_dvd_right bad Q
    omega
  have h : z+g = 3^a*(W+1) := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < Q)
    change Q*(W+1)=_ at start
    change Q*g+1=_ at period
    rw [mul_add,e,mul_left_comm Q (3^a),start,← period]
    ring
  have small : 2*g < 3^a := by
    have := Nat.mul_le_mul_right g l
    change Q*g+1=_ at period
    omega
  have r : Q+3=2^L := by unfold Q at *; omega
  obtain ⟨y,b,c⟩ := repeat_word (by omega : 0 < L) r e
  obtain ⟨S,count,f⟩ := inverse_tree u (b:=a) le_rfl (k:=k) (by omega)
  refine ⟨y,?_,S,count,?_⟩
  · rw [pow_add,mul_comm (3^a),mul_assoc]
    exact c
  intro x hx
  obtain ⟨m,n⟩ := f x hx
  have ar := cell n small t h
  exact ⟨m,ar.1,ar.2,n.join b⟩

theorem family_clock (p : Path (k+L*j) (a+j) x y) (h : 2^(L*j) ≤ W)
    (l : 2^k*W < x) (c : Clock y t d) :
    Clock x (k+L*j+t) (a+j+d) := by
  have g : 2^(k+L*j) ≤ x := by
    rw [pow_add]
    exact (Nat.mul_le_mul_left _ h).trans l.le
  refine (cut_iff g).mpr ⟨t,d,?_,rfl,?_⟩
  · rwa [p.1]
  rw [p.2]

end ConjectureLab.Collatz.OddBudget
