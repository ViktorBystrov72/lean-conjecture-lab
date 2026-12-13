module

public import ConjectureLab.CollatzLeftPhases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A finite test for a lower bound on the number of contacts

For each reference position choose the last grid point strictly
before the input endpoint. A proposed upper bound on the number
of contacts then limits the output endpoint. This is incompatible
with growth if the corresponding row inequality holds.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace CutPairs
open Finset

noncomputable section

open Choices Cuts

variable {A : ℕ → Prop} {X Z B Y F : ℕ → ℕ} {x y z w a b p q i j k H : ℕ}

variable {t d u N : ℕ}

theorem LowerCycle.sector (c : LowerCycle A Z B q) (h : Region A) (v : ℕ) :
    ∃ i < q, ∃ a b, v+q*a = origin Z q (Z i)+q*b+1 := by
  let f : Fin q → Fin q := fun i => ⟨_,Nat.mod_lt (origin Z q (Z i.val)) c.long⟩
  have inj : Function.Injective f := by
    intro i j eq
    exact Fin.ext (c.distinct h i.isLt j.isLt (congrArg Fin.val eq))
  obtain ⟨i,e⟩ := Finite.surjective_of_injective inj ⟨_,Nat.mod_lt (v+q-1) c.long⟩
  have eq := Tally.shift_eq (congrArg Fin.val e.symm)
  change v+q-1+q*(origin Z q (Z i.val)/q)=origin Z q (Z i.val)+q*((v+q-1)/q) at eq
  refine ⟨i,i.isLt,origin Z q (Z i.val)/q+1,(v+q-1)/q,?_⟩
  rw [Nat.mul_succ]
  have := c.long
  omega

theorem binary_growth (walk : ∀ i < p, Allowed (X i) (X (i+1))) :
    3^weight X p*(X 0+1) ≤ 2^p*(X p+1) := by
  induction p with
  | zero => simp [weight]
  | succ p ih =>
    have prev := ih (fun i lt => walk i (by omega))
    calc
      _ = 3^rise (X p) (X (p+1))*(3^weight X p*(X 0+1)) := by rw [weight_next,pow_add]; ring
      _ ≤ 3^rise (X p) (X (p+1))*(2^p*(X p+1)) := Nat.mul_le_mul_left _ prev
      _ = 2^p*(3^rise (X p) (X (p+1))*(X p+1)) := by ring
      _ ≤ 2^p*(2*(X (p+1)+1)) := Nat.mul_le_mul_left _ (rise_bounds (walk p (by omega))).2
      _ = _ := by rw [pow_succ,mul_assoc]

theorem contradict_row (before : 3^b*z < 3^a*(x+1)) (after : 3^(a+d)*(y+1) ≤ 3^(b+u)*w)
    (growth : 3^u*(x+1) ≤ 2^t*(y+1)) (cert : 2^t*w ≤ 3^d*z) : False := by
  have l := Nat.mul_lt_mul_of_pos_left before (show 0 < 3^u*3^d by positivity)
  have r := Nat.mul_le_mul_left (2^t) after
  have g := Nat.mul_le_mul_left (3^a*3^d) growth
  have k := Nat.mul_le_mul_left (3^b*3^u) cert
  rw [pow_add,pow_add] at r
  nlinarith only [l,r,g,k]

def Test (Z B : ℕ → ℕ) (q t N i j d : ℕ) : Prop :=
  j < q ∧ q*levels B j + i*levels B q + t*levels B q =
    q*levels B i + j*levels B q + q*d + N+1 ∧ 2^t*Z j ≤ 3^d*Z i

theorem LowerCycle.window (c : LowerCycle A Z B q) (h : Region A)
    (rows : ∀ i < q, ∃ j d, Test Z B q t N i j d)
    (walk : ∀ i < t, Allowed (X i) (X (i+1))) (safe : ∀ i < t, Safe A Z q (X (i+1))) :
    N < total Z q X t := by
  by_contra! bad
  obtain ⟨i,li,a,b,e⟩ := c.sector h (height Z q (X 0))
  obtain ⟨j,d,lj,num,cert⟩ := rows i li
  have before : 3^b*Z i < 3^a*(X 0+1) := by
    rw [← not_le,height_order li (c.positive h i)]
    omega
  have after : 3^(a+d)*(X t+1) ≤ 3^(b+weight X t)*Z j := by
    rw [height_order lj (c.positive h j),Nat.mul_add,Nat.mul_add]
    have := c.exact h li.le
    have := c.exact h lj.le
    have := c.path h walk safe
    omega
  exact contradict_row before after (binary_growth walk) cert

end
end CutPairs
end ConjectureLab.Collatz
