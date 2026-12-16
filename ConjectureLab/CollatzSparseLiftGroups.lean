module

public import ConjectureLab.CollatzSparseLiftCells
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equivalence between a primitive phase and its group members

The group index absorbs the exact valuation of the source plus one.
Scaling by a power of two and working with cross products keep the
translation between phases and starts in the natural numbers.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive.TwoRuns.Lifts

open Frontier Finset

noncomputable section

variable {n m a b c x y z k h i j u v s t r d q w : ℕ}

variable {l e f U V W Z : ℕ}

def ExactThree (x h : ℕ) := 3^h ∣ x ∧ ¬3^(h+1) ∣ x

theorem valuation (p : 0 < x) : ∃ h, ExactThree x h := by
  obtain ⟨h,y,unit,v⟩ := Nat.exists_eq_pow_mul_and_not_dvd p.ne' 3 (by decide)
  refine ⟨h,⟨y,v⟩,?_⟩
  rw [v,pow_succ]
  exact fun d => unit (Nat.dvd_of_mul_dvd_mul_left (by positivity) d)

theorem ExactThree.unique (p : ExactThree x h) (q : ExactThree x i) : h=i := by
  rcases lt_trichotomy h i with lt|eq|lt
  · exact False.elim (p.2 ((pow_dvd_pow 3 lt).trans q.1))
  · exact eq
  exact False.elim (q.2 ((pow_dvd_pow 3 lt).trans p.1))

theorem scaled (p : ¬3 ∣ w) :
    w*x ≡ w*y [MOD 3^t] ↔ x ≡ y [MOD 3^t] :=
  ⟨fun f => f.cancel_left_of_coprime ((Nat.prime_three.coprime_iff_not_dvd.mpr p).pow_left _),
    fun f => f.mul_left _⟩

theorem rescale (g : Gap c j w) (depth : a=j+l) (h t : ℕ) :
    2^(n+k+1)*(2^h*(2^(c-j)*v)) ≡ 2^(l+h)*w [MOD 3^t] ↔
      2^(n+k+1+c)*v ≡ 2^a*w [MOD 3^t] := by
  have clean (m : ℕ) : ¬3 ∣ 2^m := fun d => (by
    have v := Nat.prime_three.dvd_of_dvd_pow d
    omega)
  rw [← scaled (clean j),← scaled (clean h) (x:=2^(n+k+1+c)*v),g.even_shift v,
    depth,pow_add 2 l,pow_add 2 j]
  ring_nf

theorem RootPhase.change (r : RootPhase n k l U W)
    (unit : ¬3 ∣ Z) (eq : U*Z=V*W) : RootPhase n k l V Z := by
  have f (t : ℕ) :
      2^(n+k+1)*U ≡ 2^l*W [MOD 3^t] ↔ 2^(n+k+1)*V ≡ 2^l*Z [MOD 3^t] := by
    rw [← scaled unit,← scaled r.unit (x:=2^(n+k+1)*V),
      mul_left_comm Z,mul_comm Z U,eq,mul_left_comm W,mul_comm W V,
      mul_left_comm Z (2^l),mul_left_comm W (2^l),mul_comm W Z]
  exact ⟨unit,(f _).mp r.yes,fun e => r.no ((f _).mpr e)⟩

theorem Cell.defect_iff (p : Cell n k a c j l w x v) (h t : ℕ) :
    2^(n+k+1)*(2^h*(2^(c-j)*v)) ≡ 2^(l+h)*w [MOD 3^(l+t)] ↔ 3^t ∣ x+1 := by
  rw [rescale p.gap p.depth,p.eq,Nat.add_modEq_right_iff,pow_add 3 l]
  exact ⟨Nat.dvd_of_mul_dvd_mul_left (by positivity),Nat.mul_dvd_mul_left _⟩

theorem Cell.root_iff (p : Cell n k a c j l w x v) (h : ℕ) :
    RootPhase n k (l+h) (2^h*(2^(c-j)*v)) w ↔ ExactThree (x+1) h := by
  constructor
  · intro r
    refine ⟨(p.defect_iff _ _).mp r.yes,fun dv => r.no ?_⟩
    rw [add_assoc l h]
    exact (p.defect_iff _ _).mpr dv
  rintro ⟨yes,no⟩
  refine ⟨p.gap.unit,(p.defect_iff _ _).mpr yes,?_⟩
  rw [add_assoc l h]
  exact fun f => no ((p.defect_iff _ _).mp f)

theorem Cell.root (p : Cell n k a c j l w x v) (val : ExactThree (x+1) h) :
    Root n k (l+h) (c-j) (2^h*v) w := by
  refine ⟨?_,p.gap.den,?_⟩
  · rw [mul_left_comm]
    exact (p.root_iff _).mpr val
  have s : 2^(k+1)*(2^(c-j)*v) ≤ 3^l := by
    rw [← mul_assoc,← pow_add]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
      (show k+1+(c-j) ≤ k+c+1 by omega))).trans p.small
  rw [mul_left_comm (2^(c-j)),mul_left_comm (2^(k+1)),pow_add 3 l,mul_comm (3^l)]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) s

theorem recover (g : Gap c j w) (depth : a=j+l) (lp : 0 < l) (room : a+c ≤ n)
    (vp : 0 < v) (small : 2^(k+c+1)*v ≤ 3^l)
    (r : RootPhase n k (l+h) U W) (eq : U*w=(2^h*(2^(c-j)*v))*W) :
    ∃ x, Cell n k a c j l w x v ∧ ExactThree (x+1) h := by
  have p := r.change g.unit eq
  have low := p.yes.of_dvd (pow_dvd_pow 3 (Nat.le_add_right l h))
  obtain ⟨x,e⟩ := cell_of_unit g depth lp room vp small ((rescale g depth h l).mp low)
  exact ⟨x,e,(e.root_iff _).mp p⟩

theorem Cell.unique (p : Cell n k a c j l w x v) (q : Cell n k a c j l w y u) :
    x=y ∧ v=u := by
  have z := p.realize.1.entry.1.symm.trans q.realize.1.entry.1
  subst y
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (p.eq.trans q.eq.symm)⟩

theorem Cell.total (p : Cell n k a c j l w x v) :
    (jump x).ones=a ∧ (jump x).zeros=c ∧
      (jump x).ones+trailing ((jump x).next+1)=n+k+1+trailing v := by
  rw [p.realize.1.jump_eq]
  exact ⟨rfl,rfl,p.realize.2⟩

theorem group_of_start (e : Excess n k x a c) (room : a+c < n) :
    ∃ j l w h v, Cell n k a c j l w x v ∧ ExactThree (x+1) h ∧
      Root n k (l+h) (c-j) (2^h*v) w ∧
      (jump x).ones+trailing ((jump x).next+1)=n+k+1+trailing v ∧
      (2^n < 2*(x+1) ↔ 3^l < 2^(k+c+2)*v) := by
  obtain ⟨j,w,g⟩ := gap_exists e.zeros
  obtain ⟨v,p⟩ := cell_exists e g room.le
  obtain ⟨h,o⟩ := valuation (Nat.succ_pos x)
  exact ⟨j,a-j,w,h,v,p,o,p.root o,p.total.2.2,p.upper room⟩

theorem group_separate {a' c' j' l' w' v' h' : ℕ}
    (p : Cell n k a c j l w x v) (q : Cell n k a' c' j' l' w' y v')
    (o : ExactThree (x+1) h) (o' : ExactThree (y+1) h') (cut : c' ≤ k)
    (eq : l'+h'=l+h+i) (close : 3^i*2^((c-j)-(c'-j')) ≤ 2^(k+1)) :
    i=0 ∧ 2^(c'-j')*(2^h'*v')*w=2^(c-j)*(2^h*v)*w' := by
  have z := q.root o'
  rw [eq] at z
  exact (p.root o).separate z (by omega) close

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive.TwoRuns.Lifts
