module

public import ConjectureLab.CollatzProgressionSaving
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The last binary digit changes the answer in every odd progression

Let t be the least common time at this depth. At t minus one
some odd target cannot be reached from the witness class. At
t plus k we can reach that target from any input class. Adding
M times 2^(t+k) to the input gives exactly the switch needed
for a saving of k plus one.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Progressions
open Finset

noncomputable section

open Positions Frontier Partners Savings

variable {M d t b a k p : ℕ}

theorem Sharp.miss (g : Sharp M d t) (odd : ¬2 ∣ M) (hd : 0<d) (b : ℕ) :
    ∃ v, ¬3 ∣ v ∧ ¬2 ∣ v ∧ ¬∃ y, Path (t-1) d y v ∧ y ≡ b [MOD M] := by
  have h : ¬∀ v, ¬3 ∣ v → ∃ y, Path (t-1) d y v ∧ y ≡ b [MOD M] :=
    fun f => g.2 (((spans_iff odd hd b).mpr f).routes (by omega) hd)
  obtain ⟨v,r⟩ := not_forall.mp h
  obtain ⟨u,e⟩ := Classical.not_imp.mp r
  by_cases q : 2 ∣ v
  · have z : 3 ∣ M*3^d := dvd_mul_of_dvd_right (dvd_pow_self 3 hd.ne') _
    have c := odd_prod odd d
    have l : M*3^d+v ≡ v [MOD M*3^d] := by simp [Nat.ModEq]
    exact ⟨M*3^d+v,by omega,by omega,fun p => e ((transport l).mp p)⟩
  exact ⟨v,u,q,e⟩

theorem Sharp.switch (g : Sharp M d t) (odd : ¬2 ∣ M) (hd : 0<d) (a b k : ℕ) :
    ∃ n, 0<n ∧ n ≡ a [MOD M] ∧ ¬ToClass M b d (k+1) n ∧
      ToClass M b d (k+1) (M*2^(t+k)+n) := by
  obtain ⟨v,u,h,e⟩ := g.miss odd hd b
  obtain ⟨n,q,f⟩ := g.1.later (Nat.le_add_right t k) v u a
  have pn : 0<n := by
    by_contra! r
    have w := image_of_path q
    rw [show n=0 by omega,zero_image] at w
    exact (Nat.mul_pos (Nat.two_pow_pos _) (by omega : 0<v)).ne w
  have r : Read d n (t+k) v := ⟨image_of_path q,h⟩
  refine ⟨n,pn,f,?_,g.1.enough (Nat.add_pos_right _ pn) hd ?_ b⟩
  · rw [read_iff r pn,show t+k-(k+1)=t-1 by omega]
    exact fun p => e p.2
  rw [mul_comm M,r.add pn M,← add_assoc,pow_succ]
  have co := odd_prod odd d
  rw [mul_comm M] at co
  exact Nat.mul_dvd_mul_left _ (by omega)

def Repeats (M a b d k p : ℕ) :=
  ∀ n, 0<n → n ≡ a [MOD M] → (ToClass M b d k (M*p+n) ↔ ToClass M b d k n)

theorem Repeats.multiple (q : Repeats M a b d k p) (r : ℕ) : Repeats M a b d k (r*p) := by
  intro n pn e
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.succ_mul,mul_add,add_comm (M*(r*p)),add_assoc]
    have l : M*(r*p)+n ≡ n [MOD M] := Nat.mul_add_mod _ _ _
    exact (q _ (Nat.add_pos_right _ pn) (l.trans e)).trans ih

theorem Sharp.period (g : Sharp M d t) (odd : ¬2 ∣ M) (hd : 0<d) (hk : 0<k)
    (a b p : ℕ) : Repeats M a b d k p ↔ 2^(t+k) ∣ p := by
  constructor
  · intro q
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · exact dvd_zero _
    obtain ⟨j,u,od,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hp.ne' 2 (by decide)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    by_contra bad
    have le : j ≤ t+k := by
      by_contra! lt
      exact bad (eq.symm ▸ dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega)) _)
    obtain ⟨n,pn,r,lo,hi⟩ := g.switch odd hd a b k
    have w := q.multiple (2^(t+k-j)) n pn r
    have h : u = 2*(u/2)+1 := by omega
    have m : M*(2^(t+k-j)*p)+n =
        M*(2^(t+(k+1))*(u/2))+(M*2^(t+k)+n) := by
      rw [eq,← mul_assoc (2^_),← pow_add,Nat.sub_add_cancel le,← add_assoc t,pow_succ]
      conv_lhs => rw [h]
      ring
    rw [m,g.1.block (Nat.add_pos_right _ pn) hd] at w
    exact lo (w.mp hi)
  · rintro ⟨q,rfl⟩ n pn _
    exact g.1.block pn hd q k b

end
end Progressions
end ConjectureLab.Collatz
