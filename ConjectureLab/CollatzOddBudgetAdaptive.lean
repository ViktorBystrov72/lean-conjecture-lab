module

public import ConjectureLab.CollatzOddBudgetDecode
public import ConjectureLab.CollatzGapRate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform early stopping under the rational Subspace Theorem

Every admissible reading can be realized by a short inverse branch
after padding the omitted part by M extra binary places. The actual
padded start and this auxiliary input are close on the binary scale.
The known meeting estimate then forces agreement of all ballots.
-/

@[expose] public section
namespace ConjectureLab.Collatz.OddBudget

open Partners Delays SparseGap Filter

variable {x y z v r i j L M a b q W R s u t d k w : ℕ}

theorem lift_read (h : a ≤ M) (e : Read W (3*a) a a y) (q : ℕ) :
    ∃ v, Path (M+q+3*a) a v y ∧ Nat.dist v (2^(M+q)*W) ≤ 2^(M+q+3*a) := by
  obtain ⟨v,p⟩ : ∃ v, Path (M+q+3*a) a v y := by
    by_cases l : a=0
    · subst a
      exact ⟨_,halves _ _⟩
    obtain ⟨S,card,p⟩ := inverse_tree (e.unit (by omega)) (d:=a)
      (b:=0) (Nat.zero_le _) (k:=M+q+3*a) (by omega)
    obtain ⟨v,vh⟩ := Finset.card_pos.mp (card.symm ▸ Nat.two_pow_pos 0)
    exact ⟨v,(p _ vh).2⟩
  refine ⟨v,p,?_⟩
  have f := quarter_offset p
  have l := Nat.mul_le_mul_left (2^(M+q)) e.lo
  have g := Nat.mul_lt_mul_of_pos_left e.hi (Nat.two_pow_pos (M+q))
  simp only [Nat.sub_self,pow_zero,one_mul] at l g
  rw [mul_left_comm,← mul_assoc (2^(M+q)) (2^(3*a)),← pow_add] at l
  rw [mul_add,mul_left_comm (2^(M+q)) (3^a),← mul_assoc,← pow_add] at g
  have b := Nat.le_mul_of_pos_left (2^(M+q+3*a)) (by positivity : 0 < (3:ℕ)^a)
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3:ℕ)^a)
  rw [← Nat.dist_mul_left]
  unfold Nat.dist
  omega

theorem lifted (lo : 2^q*W ≤ x) (hi : x < 2^q*(W+1))
    (h : 3*M ≤ R) (e : Row W M R a u z) :
    ∃ v, Path (M+q+R) u v z ∧ Nat.dist v (2^M*x) ≤ 2^(M+q+3*M+1) := by
  obtain ⟨l,_,y,r,rfl,rfl⟩ := e
  obtain ⟨v,p,b⟩ := lift_read l r q
  refine ⟨v,?_,?_⟩
  · rw [show M+q+R=M+q+3*a+(R-3*a) by omega]
    exact p.join ⟨rfl,rfl⟩
  have i := Nat.mul_le_mul_left (2^M) lo
  have j := Nat.mul_lt_mul_of_pos_left hi (Nat.two_pow_pos M)
  rw [← mul_assoc,← pow_add] at i
  rw [← mul_assoc,← pow_add,Nat.mul_succ] at j
  have b₁ := Nat.pow_le_pow_right (by decide : 0 < 2) (show M+q+3*a ≤ M+q+3*M by omega)
  have b₂ := Nat.pow_le_pow_right (by decide : 0 < 2) (show M+q ≤ M+q+3*M by omega)
  rw [pow_succ']
  unfold Nat.dist at *
  omega

/-- All rows stopping within budget agree as soon as the uniform
meeting estimate applies at the residual precision. -/
theorem all_rows (f : Fast k M) (lo : 2^q*W ≤ x) (hi : x < 2^q*(W+1))
    (h : 3*M ≤ R) (cap : oddSteps (q+R) x ≤ M)
    (precise : M^2 ≤ k*(R-(3*M+1))) :
    Agree W M R (oddSteps (q+R) x) (orbit shortcut (q+R) x) := by
  intro a b z e
  obtain ⟨v,p,g⟩ := lifted lo hi h e
  have l := (show Path (q+R) (oddSteps (q+R) x) x (orbit shortcut (q+R) x)
    from ⟨rfl,rfl⟩).pad M
  rw [← add_assoc] at l
  have m := f.meet g (p.2.le.trans e.2.1) (l.2.le.trans cap)
    (by rw [show M+q+R-(M+q+3*M+1)=R-(3*M+1) by omega]; exact precise)
  exact ⟨p.2.symm.trans (m.2.trans l.2),p.1.symm.trans (m.1.trans l.1)⟩

/-- The constants entering the adaptive rule need no known threshold.
The only external premise in this asymptotic statement is the rational
case of the Subspace Theorem. -/
theorem subquadratic (f : Sparse.RationalCase) (k : ℕ) :
    ∀ᶠ M : ℕ in atTop, ∀ {x q W R : ℕ},
      2^q*W ≤ x → x < 2^q*(W+1) → 3*M ≤ R → oddSteps (q+R) x ≤ M →
      M^2 ≤ k*(R-(3*M+1)) →
      Agree W M R (oddSteps (q+R) x) (orbit shortcut (q+R) x) := by
  filter_upwards [fast f k] with M p
  intro x q W R
  exact all_rows p

end ConjectureLab.Collatz.OddBudget
