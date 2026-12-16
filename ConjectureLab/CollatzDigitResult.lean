module

public import ConjectureLab.CollatzDigitWidth
import Mathlib.Tactic.Positivity

/-!
# Exact first arrival from the balanced rational-base conversion

Only the last nonzero digit and a bounded number of short suffixes
are needed alongside the finite-state transition products.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Diagonal

open Delays

variable {H K x y z i j h e n w a b u d v m N t c D J : ℕ}

def lengthSignal (ds : List ℕ) (N : ℕ) : Prop :=
  N ≤ ds.length ∧ (∀ i, i+1=N → ds[i]? ≠ some 0) ∧
  ∀ i, N ≤ i → i < ds.length → ds[i]? = some 0

theorem WordLength.signal (len : WordLength b a x N) (l : N ≤ n) :
    lengthSignal (bits b a x n) N := by
  refine ⟨by rwa [bits_length],?_,?_⟩
  · rintro i rfl
    rw [bits_get _ _ _ _ _ l]
    exact fun h => (digit_last len).ne' (Option.some.inj h)
  intro i g k
  rw [bits_length] at k
  rw [bits_get _ _ _ _ _ k,digit_late len g]

theorem lengthSignal.le {ds : List ℕ} (s : lengthSignal ds N)
    (t : lengthSignal ds n) : N ≤ n := by
  by_contra! g
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N ≠ 0 by omega)
  exact s.2.1 i rfl (t.2.2 i (by omega) s.1)

theorem lengthSignal.unique {ds : List ℕ} (s : lengthSignal ds N)
    (t : lengthSignal ds n) : N=n := le_antisymm (s.le t) (t.le s)

def wordFinish (b a H v : ℕ) (ds : List ℕ) (m c D : ℕ) : Prop :=
  c < b ∧ ∃ h e, collect b a H v (ds.take m) = some (h,e) ∧
    let z := recover H h e (restore b a (ds.drop m))
    orbit shortcut c z = 4 ∧ H+D = (a+b)*m + c+2+h+oddSteps c z

theorem wordFinish_iff (l : m ≤ n) (f : cut b a x n=0) :
    wordFinish b a H v (bits b a x n) m c D ↔ finish b a H v x m c D := by
  simp only [wordFinish,finish,bits_take l,collect_eq,suffix_value l f]

def wordForecast (b a H K v : ℕ) (ds : List ℕ) (D : ℕ) : Prop :=
  ∃ N, lengthSignal ds N ∧ ∃ m c, N ≤ m+3^H*2^(b+1) ∧ m ≤ N+3^H*K ∧
    wordFinish b a H v ds m c D

theorem wordForecast_iff (len : WordLength b a x N) (l : N+3^H*K ≤ n) :
    wordForecast b a H K v (bits b a x n) D ↔ forecast b a H K v x N D := by
  have t := len.signal (show N ≤ n by omega)
  have f := len.zero.mpr (show N ≤ n by omega)
  constructor
  · rintro ⟨M,g,m,c,r,s,u⟩
    have e := g.unique t
    subst M
    exact ⟨m,c,r,s,(wordFinish_iff (s.trans l) f).mp u⟩
  rintro ⟨m,c,r,s,u⟩
  exact ⟨N,t,m,c,r,s,(wordFinish_iff (s.trans l) f).mpr u⟩

/-- The left hand side uses the input, fixed tables, and bounded suffix tests.
The right hand side is the exact semantic class matched by the computation. -/
theorem parallel_forecast_iff (p : 0 < x) (q : 3^a < 2^b)
    (bound : capacity b a H K) (iv : inverse b a H v)
    (g : 3^a*J + (2^b-1) ≤ 2^b*J)
    (l : 3^a*Nat.clog 2 (x+1)+3^H*K ≤ 2^j) :
    wordForecast b a H K v (parallel b a J j x 0).2 D ↔
      ∃ m c d, c < b ∧ stays b a H x m ∧ Clock x (b*m+c+2) d ∧ D=b*m+c+2+d := by
  obtain ⟨N,len⟩ := exists_wordLength q x
  have u := (Nat.add_le_add_right (length_limit q len) (3^H*K)).trans l
  rw [parallel_row q.le g (Nat.zero_le x) (Nat.zero_le J)]
  simp only [row, Nat.sub_zero]
  exact (wordForecast_iff len u).trans (forecast_iff p q bound iv len)

theorem parallel_arrival (p : 0 < x) (q : 3^a < 2^b)
    (bound : capacity b a H K) (iv : inverse b a H v)
    (g : 3^a*J + (2^b-1) ≤ 2^b*J)
    (l : 3^a*Nat.clog 2 (x+1)+3^H*K ≤ 2^j)
    (s : wordForecast b a H K v (parallel b a J j x 0).2 D) : Arrival x D := by
  obtain ⟨_,_,_,_,_,cl,rfl⟩ := (parallel_forecast_iff p q bound iv g l).mp s
  exact cl.first.2

end ConjectureLab.Collatz.Diagonal
