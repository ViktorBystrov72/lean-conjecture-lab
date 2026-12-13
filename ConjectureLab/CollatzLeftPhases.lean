module

public import ConjectureLab.CollatzLeftOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Phases of the left endpoint cycle

The integer potential orders all scaled reference endpoints.
Along the reference cycle the path inequality is an equality,
so the level increment modulo the period is fixed.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace CutPairs
open Finset

noncomputable section

open Choices Cuts

variable {A : ℕ → Prop} {X Z B Y F : ℕ → ℕ} {x y z w a b p q i j k H : ℕ}

theorem height_add (Z : ℕ → ℕ) (q : ℕ) (eq : x+1=3^a*(y+1)) :
    height Z q x = height Z q y + q*a := by
  have one (i : ℕ) (hi : i ∈ range q) :
      rankAt (offset Z q) x (Z i) = rankAt (offset Z q) y (Z i) + a :=
    scale_exact ((Nat.add_le_add_right (Nat.sub_le (Z i) 1) 1).trans
      (below_offset (mem_range.mp hi))) eq
  have all := sum_congr rfl one
  rw [sum_add_distrib,sum_const,card_range] at all
  exact all

theorem height_mono (Z : ℕ → ℕ) (q : ℕ) (le : x ≤ y) : height Z q x ≤ height Z q y :=
  sum_le_sum fun _ _ => scale_mono _ _ le

theorem height_strict (lt : j < q) (pz : 0 < Z j) (eq : x+1=3^b*Z j) (small : x < y) :
    height Z q x < height Z q y := by
  apply sum_lt_sum (fun _ _ => scale_mono _ _ small.le)
  refine ⟨j,mem_range.mpr lt,?_⟩
  exact scale_gap ((Nat.add_le_add_right (Nat.sub_le (Z j) 1) 1).trans
    (below_offset lt)) (by rwa [Nat.sub_add_cancel pz]) small

theorem height_order (lt : j < q) (pz : 0 < Z j) :
    3^a*(x+1) ≤ 3^b*Z j ↔ height Z q x + q*a ≤ origin Z q (Z j) + q*b := by
  obtain ⟨u,eu⟩ : ∃ u, u+1=3^a*(x+1) :=
    ⟨_,Nat.sub_add_cancel (show 0 < 3^a*(x+1) by positivity)⟩
  obtain ⟨v,ev⟩ : ∃ v, v+1=3^b*Z j :=
    ⟨_,Nat.sub_add_cancel (show 0 < 3^b*Z j by positivity)⟩
  have e : v+1=3^b*(Z j-1+1) := by rwa [Nat.sub_add_cancel pz]
  rw [origin,← height_add Z q eu,← height_add Z q e,← eu,← ev,Nat.add_le_add_iff_right]
  exact ⟨height_mono Z q,fun h => le_of_not_gt (fun g => not_lt_of_ge h (height_strict lt pz ev g))⟩

theorem LowerCycle.track (c : LowerCycle A Z B q) (h : Region A) (le : i ≤ j) :
    origin Z q (Z j)+j*levels B q+q*levels B i ≤
      origin Z q (Z i)+i*levels B q+q*levels B j := by
  induction j,le using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have e := c.advance h (c.edge j)
    rw [levels_next,Nat.succ_mul,Nat.mul_add]
    omega

theorem LowerCycle.exact (c : LowerCycle A Z B q) (h : Region A) (le : i ≤ q) :
    origin Z q (Z i)+i*levels B q = origin Z q (Z 0)+q*levels B i := by
  have one := c.along h c.edge i
  have two := c.track h le
  rw [c.loop] at two
  omega

theorem LowerCycle.distinct (c : LowerCycle A Z B q) (h : Region A) (li : i < q) (lj : j < q)
    (eq : origin Z q (Z i) % q = origin Z q (Z j) % q) : i=j := by
  have sh := Tally.shift_eq eq
  let a := origin Z q (Z j)/q
  let b := origin Z q (Z i)/q
  have f : 3^a*Z i ≤ 3^b*Z j := by
    have e := (height_order (a := a) (b := b) (x := Z i-1) lj (c.positive h j)).mpr sh.le
    rwa [Nat.sub_add_cancel (c.positive h i)] at e
  have g : 3^b*Z j ≤ 3^a*Z i := by
    have e := (height_order (a := b) (b := a) (x := Z j-1) li (c.positive h i)).mpr sh.ge
    rwa [Nat.sub_add_cancel (c.positive h j)] at e
  have v := (start_separated (c.inside i) (c.inside j) h (le_antisymm f g)).2
  exact le_antisymm (le_of_not_gt (fun r => c.simple h r li v.symm))
    (le_of_not_gt (fun r => c.simple h r lj v))

theorem LowerCycle.coprime (c : LowerCycle A Z B q) (h : Region A) :
    Nat.Coprime q (levels B q) := by
  let d := Nat.gcd q (levels B q)
  have pos : 0 < d := Nat.gcd_pos_of_pos_left _ c.long
  obtain ⟨i,li⟩ := Nat.gcd_dvd_left q (levels B q)
  obtain ⟨j,lj⟩ := Nat.gcd_dvd_right q (levels B q)
  change q=d*i at li
  change levels B q=d*j at lj
  change d=1
  by_contra! ne
  have pi : 0 < i := Nat.pos_of_mul_pos_left (li ▸ c.long : 0 < d*i)
  have lt : i < q := by
    rw [li]
    simpa using Nat.mul_lt_mul_of_pos_right (show 1 < d by omega) pi
  have tie : i*levels B q=q*j := by rw [lj,li]; ring
  have e := c.exact h lt.le
  rw [tie] at e
  apply pi.ne'
  apply c.distinct h lt c.long
  simpa only [Nat.add_mul_mod_self_left] using congrArg (fun v => v%q) e

end
end CutPairs
end ConjectureLab.Collatz
