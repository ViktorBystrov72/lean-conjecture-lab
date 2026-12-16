module

public import ConjectureLab.CollatzDigitBlocks
public import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A uniform missing block for any nonrecurrent state

Nonrecurrence means that the state fails the bounded-gap property on
every family of prefix intervals. A fixed fraction can then be removed
at each level of a coarser radix expansion.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Digit
open Finset
open scoped Classical
noncomputable section

variable {σ : Type*} {s : ℕ → σ} {c : σ}
variable {b J B p k i q : ℕ}

def Recurrent (s : ℕ → σ) (c : σ) : Prop :=
  ∃ P B J : ℕ, 0 < P ∧ 1 < B ∧ 0 < J ∧ Recurs s c P B J

private theorem shrink (hb : 1 < B)
    (rep : ∀ p > 0, rows s (B*J) p = rows s J p)
    (hp : 0 < p) (g : c ∉ rows s J p) (k : ℕ) :
    ∀ i < B^k, c ∉ rows s J (p*B^k+i) := by
  induction k with
  | zero =>
    intro i hi
    simpa [show i = 0 by rw [pow_zero] at hi; omega] using g
  | succ k ih =>
    intro i hi
    have h : 0 < B := by omega
    have v := (Nat.div_lt_iff_lt_mul h).mpr (by rwa [pow_succ] at hi : i < B^k*B)
    have f := expand_rows (J:=J) s (p*B^k+i/B) (Nat.mod_lt i h)
    rw [rep _ (by positivity)] at f
    have w := fun a => ih _ v (f a)
    simpa only [pow_succ,add_mul,mul_assoc,Nat.add_assoc,Nat.div_add_mod' i B]
      using w

private theorem inactive (hj : 0 < J) (hb : 1 < B)
    (rep : ∀ p > 0, rows s (B*J) p = rows s J p)
    (hp : 0 < p) (g : c ∉ rows s J p) (k : ℕ) :
    c ∉ rows s (B^k*J) p := by
  intro f
  obtain ⟨r,v,e⟩ := mem_rows.mp f
  apply shrink hb rep hp g k _ ((Nat.div_lt_iff_lt_mul hj).mpr v)
  apply mem_rows.mpr
  refine ⟨r%J,Nat.mod_lt _ hj,?_⟩
  rwa [add_mul,mul_assoc,Nat.add_assoc,Nat.div_add_mod' r J]

private theorem extend_gap (hb : 1 < B)
    (rep : ∀ p > 0, rows s (B*J) p = rows s J p)
    (hp : 0 < p) (h : i < B^k) (g : c ∉ rows s J (p*B^k+i))
    {N : ℕ} (w : k ≤ N) : ∃ i < B^N, c ∉ rows s J (p*B^N+i) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le w
  have h₀ : 0 < B := by omega
  have b : 0 < B^n := by positivity
  have u := shrink hb rep (by positivity) g n 0 b
  refine ⟨i*B^n,by rw [pow_add]; exact Nat.mul_lt_mul_of_pos_right h b,?_⟩
  simpa only [pow_add,add_mul,mul_assoc,Nat.add_zero] using u

private theorem uniform_gap [Finite σ] (f : Reader J s) (g : Reader B s)
    (hj : 0 < J) (hb : 1 < B) (rep : ∀ p > 0, rows s (B*J) p = rows s J p)
    (bad : ¬Recurrent s c) : ∃ N : ℕ, ∀ p > 0, ∃ i < B^N, c ∉ rows s J (p*B^N+i) := by
  have a (p : ℕ) (hp : 0 < p) : ∃ k, ∃ i < B^k, c ∉ rows s J (p*B^k+i) := by
    by_contra! l
    exact bad ⟨p*J,B,J,by positivity,hb,hj,recurs_of_rows hj l⟩
  have t (x : σ) (r : ∃ p > 0, s p = x) :
      ∃ k, ∃ i < B^k, ∀ p > 0, s p = x → c ∉ rows s J (p*B^k+i) := by
    obtain ⟨p,hp,rfl⟩ := r
    obtain ⟨k,i,h,w⟩ := a p hp
    refine ⟨k,i,h,?_⟩
    intro y hy o v
    obtain ⟨j,e,b⟩ := mem_rows.mp v
    have h₀ : 0 < B := by omega
    have q := g.suffix hb hy hp o k i h
    have d := f _ _ (by positivity) (by positivity) q j e
    exact w (mem_rows.mpr ⟨j,e,d.symm.trans b⟩)
  choose! n j l u using t
  obtain ⟨N,m⟩ := Finite.exists_le n
  refine ⟨N,fun p hp => ?_⟩
  have e : ∃ q > 0, s q = s p := ⟨p,hp,rfl⟩
  exact extend_gap hb rep hp (l _ e) (u _ e p hp rfl) (m _)

/-- The excluded subblock depends on the prefix, but works at every
remaining depth, including at the root where leading zeros need care. -/
theorem Reader.gap [Finite σ] (h : Reader b s) (v : 1 < b) (bad : ¬Recurrent s c) :
    ∃ J H : ℕ, 0 < J ∧ 1 < H ∧ ∀ p : ℕ, ∃ i < H,
      ∀ n : ℕ, c ∉ rows s (H^n*J) (p*H+i) := by
  obtain ⟨J,B,a,m,f,g,rep⟩ := h.repeat v
  obtain ⟨N,e⟩ := uniform_gap f g a m rep bad
  refine ⟨J,B^(N+1),a,one_lt_pow₀ m (by omega),?_⟩
  intro p
  obtain ⟨i,o,w⟩ := e (p*B+1) (Nat.succ_pos _)
  have u : B^N+i < B^(N+1) := by
    have t := Nat.mul_le_mul_right (B^N) (show 2 ≤ B by omega)
    rw [pow_succ']
    omega
  refine ⟨B^N+i,u,fun n => ?_⟩
  have h₀ : 0 < B := by omega
  rw [← pow_mul,show p*B^(N+1)+(B^N+i) = (p*B+1)*B^N+i by rw [pow_succ']; ring]
  exact inactive a m rep (by positivity) w _

end
end ConjectureLab.Collatz.Digit
