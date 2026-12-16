module

public import ConjectureLab.CollatzSparseWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An affine bound on every stretch between low sources

A low source starts a stretch. The q high sources following it
consume q units of the variable budget. An affine majorant for
a single stretch can therefore be summed without enumerating
compositions of the pair count. The low and high counts are
the very same ones that occur in the logarithmic estimate.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive

section

variable {x t i j d a b k n p z m B D N C L J A H l q s u : ℕ}

theorem Allowance.restrict (e : Allowance m N k D) (size : n ≤ N) (few : i ≤ k) :
    Allowance m n i D := by
  intro x j t d w floor small le
  exact e w floor (small.trans_le (Nat.pow_le_pow_right (by decide) size)) (le.trans few)

/-- A bound for a low source followed by at most J high sources. -/
def Tariff (m n J A B : ℕ) : Prop :=
  ∀ ⦃q : ℕ⦄, q ≤ J → Allowance m n (q+1) (A+q*B)

theorem Tariff.flat (e : Allowance m N k D)
    (pass : n ≤ N ∧ J+1 ≤ k ∧ D ≤ A) : Tariff m n J A B := by
  intro q v
  exact (e.restrict pass.1 (by omega)).le (by omega)

theorem Tariff.extend (h : Tariff m n L A B) (e : Allowance m N k D)
    (pass : n ≤ N ∧ J+1 ≤ k ∧ D ≤ A+(L+1)*B) : Tariff m n J A B := by
  intro q v
  rcases le_or_gt q L with le|lt
  · exact h le
  exact (e.restrict pass.1 (by omega)).le
    (pass.2.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right B lt) _))

/-- The final stretch is stored explicitly. The stretches already
closed at a low source have been paid for. -/
def Arcs (m n x t d l j : ℕ) : Prop :=
  t=0 ∨ (0 < l ∧ ∃ s u q, s+u=t ∧ orbit shortcut s x < 2^n ∧
    Path (q+1) d (orbit shortcut s x) u ∧ q ≤ j ∧
    ∀ ⦃J A B : ℕ⦄, j ≤ J → Tariff m n J A B →
      oddSteps s x ≤ (l-1)*A+(j-q)*B)

theorem Arcs.total (e : Arcs m n x t d l j) (floor : ∀ i ≤ t, 2^m ≤ orbit shortcut i x)
    (bound : j ≤ J) (h : Tariff m n J A B) :
    oddSteps t x ≤ l*A+j*B := by
  rcases e with rfl|⟨pl,s,u,q,rfl,small,path,le,pay⟩
  · exact Nat.zero_le _
  have old := pay bound h
  have tail := h (le.trans bound) path (fun i hi => by
    rw [← shortcut_orbit_add]
    exact floor _ (by omega)) small le_rfl
  rw [oddSteps_add]
  have h1 := congrArg (fun v => v*A) (Nat.sub_add_cancel pl)
  have h2 := congrArg (fun v => v*B) (Nat.sub_add_cancel le)
  linarith only [old,tail,h1,h2]

theorem Arcs.low (e : Arcs m n x t d l j) (floor : ∀ i ≤ t, 2^m ≤ orbit shortcut i x)
    (small : orbit shortcut t x < 2^n) (w : Piece (orbit shortcut t x) b a) :
    Arcs m n x (t+(b+a)) a (l+1) j := by
  refine Or.inr ⟨Nat.succ_pos _,t,b+a,0,rfl,small,?_,Nat.zero_le _,?_⟩
  · simpa only [Nat.zero_add,orbit] using
      (Path.step (.nil 0 (orbit shortcut t x)) (by omega) w)
  intro J A B bound h
  simpa using e.total floor bound h

theorem Arcs.high (e : Arcs m n x t d l j) (small : x < 2^n)
    (large : 2^n ≤ orbit shortcut t x) (link : 0 < d)
    (w : Piece (orbit shortcut t x) b a) : Arcs m n x (t+(b+a)) a l (j+1) := by
  rcases e with rfl|⟨pl,s,u,q,rfl,lo,path,le,pay⟩
  · exact False.elim (large.not_gt small)
  rw [shortcut_orbit_add] at w
  refine Or.inr ⟨pl,s,u+(b+a),q+1,(add_assoc _ _ _).symm,lo,
    .step path (fun _ => link) w,by omega,?_⟩
  intro J A B bound h
  simpa using pay (by omega) h

theorem Path.with_arcs (path : Path i d x t) (pos : 0 < z) (low : 2^m ≤ z)
    (floor : ∀ u ≤ t, z ≤ orbit shortcut u x) (small : x < 2^n) :
    ∃ l j, i=l+j ∧ (0 < i → 0 < l) ∧ Mass z n x t l j ∧ Arcs m n x t d l j := by
  have px : 0 < x := pos.trans_le (floor 0 (Nat.zero_le _))
  induction path with
  | nil => exact ⟨0,0,rfl,id,Mass.start _ small,Or.inl rfl⟩
  | @step i d x t b a front link w ih =>
    have here := floor t (Nat.le_add_right _ _)
    obtain ⟨l,j,num,early,e,arcs⟩ := ih (fun u h => floor _ (by omega)) small px
    rcases lt_or_ge (orbit shortcut t x) (2^n) with lt|ge
    · exact ⟨l+1,j,by omega,by omega,e.low px pos w here lt,
        arcs.low (fun _ h => low.trans (floor _ (by omega))) lt w⟩
    have pi : 0 < i := by
      cases front with
      | nil => exact False.elim (ge.not_gt small)
      | step => omega
    exact ⟨l,j+1,by omega,fun _ => early pi,e.high px w ge,arcs.high small ge (link pi) w⟩

def Charges (m n x t l j : ℕ) : Prop :=
  ∀ ⦃J A B : ℕ⦄, j ≤ J → Tariff m n J A B → oddSteps t x ≤ l*A+j*B

theorem Minimum.arcs (e : Minimum z p) (few : ABC.valleys p z ≤ k)
    (low : 2^m ≤ z) (small : z < 2^n) :
    ∃ l j, 0 < l ∧ l+j ≤ k ∧ Mass z n z p l j ∧ Charges m n z p l j := by
  obtain ⟨d,path⟩ := Path.of_word z p
  obtain ⟨l,j,eq,h,r,c⟩ := path.with_arcs e.pos low e.least small
  have a : 0 < count z p := by rw [count,ite_eq_right e.long.ne']; omega
  refine ⟨l,j,h a,eq.ge.trans (e.pairs.le.trans few),r,?_⟩
  intro J A B bound plan
  exact c.total (fun i hi => low.trans (e.least _ hi)) bound plan

theorem Charges.bound (e : Charges m n x t l j) (few : l+j ≤ k) (enough : L ≤ l)
    (h : Tariff m n J A B) (pass : k ≤ L+J ∧ A ≤ B ∧ L*A+J*B ≤ D) :
    oddSteps t x ≤ D := by
  have bj : j ≤ J := by omega
  have v := Nat.mul_le_mul (show l-L ≤ J-j by omega) pass.2.1
  have h1 := congrArg (fun a => a*A) (Nat.sub_add_cancel enough)
  have h2 := congrArg (fun a => a*B) (Nat.sub_add_cancel bj)
  linarith only [h1,h2,v,pass.2.2,e bj h]

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive
