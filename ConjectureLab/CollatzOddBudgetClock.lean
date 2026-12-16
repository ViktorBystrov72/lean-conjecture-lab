module

public import ConjectureLab.CollatzOddBudgetVotes
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First visits from the majority pair

The first floor(log₂ x) shortcuts cannot overshoot the first visit.
The pair at that cut suffices to translate the entire remaining problem
to a small integer. The translation also preserves non-arrival.
-/

@[expose] public section
namespace ConjectureLab.Collatz.OddBudget

open Partners Delays

variable {x y z v r i j L M a b q W R s u t d : ℕ}

theorem length_lower (c : Clock x t d) (l : 2^s ≤ x) : s ≤ t :=
  (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (l.trans ((Nat.le_mul_of_pos_right _ (by positivity : 0 < (3:ℕ)^d)).trans
      (ResidueBounds.integer_window c).1))

theorem length_upper (c : Clock x t d) (l : x < 2^(s+1)) (p : d ≤ M) :
    t ≤ s+2*M+1 := by
  have h := (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) d).trans
    (Nat.pow_le_pow_right (by decide) p)
  rw [← pow_mul] at h
  have b : 2^t < 2^(s+2*M+1+1) := by
    refine (ResidueBounds.integer_window c).2.trans_le ?_
    rw [pow_succ',show s+2*M+1=s+1+2*M by omega,pow_add 2 (s+1)]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul l.le h)
  by_contra! bad
  exact b.not_ge (Nat.pow_le_pow_right (by decide) bad)

theorem suffix (c : Clock x t d) (l : s ≤ t) :
    ∃ k b, Clock (orbit shortcut s x) k b ∧ t=s+k ∧ d=oddSteps s x+b := by
  have u := (oddSteps_mono l x).trans_eq c.path.2
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le l
  obtain ⟨b,f⟩ := Nat.exists_eq_add_of_le u
  refine ⟨k,b,⟨shortcut_positive c.pos _,?_,?_⟩,e,f⟩
  · have h := c.hit
    rw [e,f,grow_add,restore,grow_scale,pow_add] at h
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) h
  intro j hj v g
  apply c.earlier (oddSteps s x+j) (by omega) (s+v)
  rw [grow_add,restore,grow_scale,g,pow_add]

theorem cut_iff (l : 2^s ≤ x) :
    Clock x t d ↔
      ∃ k b, Clock (orbit shortcut s x) k b ∧ t=s+k ∧ d=oddSteps s x+b := by
  refine ⟨fun c => suffix c (length_lower c l),?_⟩
  rintro ⟨k,b,c,rfl,rfl⟩
  have p := lt_of_lt_of_le (Nat.two_pow_pos _) l
  have e : ReachesOne step x := by
    refine (reaches_iff_grow p).mpr ⟨oddSteps s x+b,s+k,?_⟩
    rw [grow_add,restore,grow_scale,c.hit,pow_add]
  obtain ⟨j,i,h⟩ := exists_clock p e
  obtain ⟨a,v,g,r,f⟩ := suffix h (length_lower h l)
  obtain ⟨rfl,rfl⟩ := c.unique g
  rwa [← r,← f]

/-- A short suffix is guaranteed under an odd budget up to arrival. -/
def Answer (W L M R q t d : ℕ) : Prop :=
  ∃ u z k b, M < votes W L M R u z (2*M+1) ∧ Clock z k b ∧
    k+b ≤ 3*M+1 ∧ t=q+R+k ∧ d=u+b ∧ d ≤ M

/-- Exact first visits with at most M odd inputs. Even the reverse
implication only needs the budget up to q+R. -/
theorem answer_iff (lo : 2^q*W ≤ x) (hi : x < 2^q*(W+1))
    (large : 2*3^M ≤ 2^L) (cap : oddSteps (q+R) x ≤ M)
    (h : (2*M+1)*L ≤ R) (l : 2^(q+R) ≤ x) (p : x < 2^(q+R+1)) :
    Answer W L M R q t d ↔ Clock x t d ∧ d ≤ M := by
  constructor
  · rintro ⟨u,z,k,b,g,c,_,e,f,a⟩
    obtain ⟨rfl,rfl⟩ := (majority lo hi large cap h _ _).mp g
    exact ⟨(cut_iff l).mpr ⟨_,_,c,e,f⟩,a⟩
  rintro ⟨c,a⟩
  obtain ⟨k,b,g,e,f⟩ := (cut_iff l).mp c
  have := length_upper c p a
  exact ⟨_,_,_,_,(majority lo hi large cap h _ _).mpr ⟨rfl,rfl⟩,g,by omega,e,f,a⟩

theorem first (lo : 2^q*W ≤ x) (hi : x < 2^q*(W+1))
    (large : 2*3^M ≤ 2^L) (h : (2*M+1)*L ≤ R)
    (l : 2^(q+R) ≤ x) (p : x < 2^(q+R+1)) (c : Clock x t d) (a : d ≤ M) :
    ∀ i j, Answer W L M R q i j ↔ i=t ∧ j=d := by
  have cap := ((oddSteps_mono (length_lower c l) x).trans_eq c.path.2).trans a
  intro i j
  rw [answer_iff lo hi large cap h l p]
  refine ⟨fun g => g.1.unique c,?_⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨c,a⟩

end ConjectureLab.Collatz.OddBudget
