module

public import ConjectureLab.CollatzOffsetGap
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Recovering a binary offset from one residue

At width s the scaled residue w/3^a determines both a and w.
The second half uses a quotient computed from the first half.
-/

@[expose] public section
namespace ConjectureLab.Collatz.OffsetGraph

open Partners Positions Delays

variable {x y z a b d w v c s h k t : ℕ}

/-- With this sign convention the division is in the natural numbers. -/
def Read (s z a w : ℕ) : Prop :=
  Pattern s a w ∧ ∃ c, 3^a*z = w + 2^s*c

theorem Read.lift (p : Read s (z%2^s) a w) : Read s z a w := by
  obtain ⟨q,c,e⟩ := p
  refine ⟨q,c+3^a*(z/2^s),?_⟩
  calc
    _ = 3^a*(2^s*(z/2^s)+z%2^s) := by rw [Nat.div_add_mod]
    _ = _ := by rw [mul_add,e]; ring

theorem Read.append (p : Read h z a w)
    (q : Read k ((3^a*z-w)/2^h) b v) :
    Read (h+k) z (a+b) (3^b*w+2^h*v) := by
  obtain ⟨l,c,e⟩ := p
  obtain ⟨r,u,f⟩ := q
  rw [e,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (Nat.two_pow_pos h)] at f
  refine ⟨join l r,u,?_⟩
  rw [pow_add,pow_add,mul_comm (3^a),mul_assoc,e]
  calc
    _ = 3^b*w+2^h*(3^b*c) := by ring
    _ = _ := by rw [f]; ring

/-- Reduce before recursing so that the call on h bits uses only h bits. -/
def decode (s z : ℕ) : ℕ × ℕ :=
  if s ≤ 1 then (z%2^s, z%2^s) else
    let h := s/2
    let u := z%2^s
    let p := decode h (u%2^h)
    let q := decode (s-h) ((3^p.1*u-p.2)/2^h)
    (p.1+q.1, 3^q.1*p.2+2^h*q.2)
termination_by s
decreasing_by all_goals omega

theorem decode_read (s z : ℕ) : Read s z (decode s z).1 (decode s z).2 := by
  induction s using Nat.strong_induction_on generalizing z with
  | ind s ih =>
    rw [decode]
    split
    next le =>
      rcases Nat.eq_or_lt_of_le le with rfl|lt
      · by_cases e : z%2 = 0
        · simp only [pow_one,e]
          exact ⟨.nil _,z/2,by simp; omega⟩
        · simp only [pow_one,show z%2=1 by omega]
          have one : Pattern 1 1 1 := by
            simpa using (Pattern.nil 0).snoc (show 0 < 1 by decide)
          exact ⟨one,(3*z)/2,by simp; omega⟩
      · rw [show s=0 by omega]
        simp only [pow_zero,Nat.mod_one]
        exact ⟨.nil _,z,by simp⟩
    next gt =>
      let h := s/2
      let u := z%2^s
      have p := Read.lift (z:=u) (ih h (by unfold h; omega) (u%2^h))
      have r := p.append (ih (s-h) (by unfold h; omega) _)
      rw [Nat.add_sub_of_le (show h ≤ s by unfold h; omega)] at r
      exact r.lift

/-- A corresponding input residue for the shortcut map is minus z. -/
theorem realize_negative (p : Pattern s d w)
    (e : w ≡ 3^d*z [MOD 2^s]) (u : 2^s ∣ x+z) :
    ∃ y, Path s d x y ∧ 3^d*x+w=2^s*y := by
  have f := (e.add_left (3^d*x))
  rw [← mul_add] at f
  obtain ⟨y,v⟩ := Nat.modEq_zero_iff_dvd.mp
    (f.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right u _)))
  exact ⟨y,path_exact.mpr ⟨w,p,v⟩,v⟩

theorem Read.modEq (p : Read s z a w) : w ≡ 3^a*z [MOD 2^s] := by
  obtain ⟨_,u,e⟩ := p
  rw [e]
  exact (Nat.add_mul_mod_self_left _ _ _).symm

theorem decode_iff :
    decode s z = (d,w) ↔ Pattern s d w ∧ w ≡ 3^d*z [MOD 2^s] := by
  have p := decode_read s z
  constructor
  · intro eq
    rw [eq] at p
    exact ⟨p.1,p.modEq⟩
  rintro ⟨q,e⟩
  let x := 2^s-z%2^s
  have u : 2^s ∣ x+z := by
    refine ⟨1+z/2^s,?_⟩
    rw [mul_add,mul_one]
    have := Nat.div_add_mod z (2^s)
    have := Nat.mod_lt z (Nat.two_pow_pos s)
    unfold x
    omega
  obtain ⟨a,ha,ea⟩ := realize_negative p.1 p.modEq u
  obtain ⟨b,hb,eb⟩ := realize_negative q e u
  have first := ha.2.symm.trans hb.2
  rw [first,ha.1.symm,hb.1] at ea
  exact Prod.ext first (Nat.add_left_cancel (ea.trans eb.symm))

theorem test_iff (e : 3^d*z ≡ w [MOD 2^s]) :
    decode s z = (d,w) ↔ Pattern s d w := by
  rw [decode_iff,and_iff_left e.symm]

theorem clock_decode (p : 0 < x) (e : 3^d*x+w=2^t)
    (h : 2^(t-2) ∣ x+z) :
    Clock x t d ↔ decode (t-2) z = (d,w) := by
  have eq : w ≡ 3^d*z [MOD 2^(t-2)] := by
    have l : 2^(t-2) ∣ 3^d*x+w := e ▸ Nat.pow_dvd_pow _ (Nat.sub_le _ _)
    have r := dvd_mul_of_dvd_right h (3^d)
    rw [mul_add] at r
    exact Nat.ModEq.add_left_cancel (Nat.ModEq.refl _)
      ((Nat.modEq_zero_iff_dvd.mpr l).trans (Nat.modEq_zero_iff_dvd.mpr r).symm)
  rw [test_iff eq.symm,clock_iff_sum p]
  refine ⟨?_,fun q => ⟨w,q,e⟩⟩
  rintro ⟨v,g,f⟩
  rwa [Nat.add_left_cancel (f.trans e.symm)] at g

end ConjectureLab.Collatz.OffsetGraph
