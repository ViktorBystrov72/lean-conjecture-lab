module

public import ConjectureLab.CollatzDigitMachine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Word length and the block before the first arrival -/

@[expose] public section
namespace ConjectureLab.Collatz.Diagonal

open Partners Delays Finset

variable {H K x y z i j h h' e e' n w a b u d v r X Y m N t c : ℕ}

def WordLength (b a x N : ℕ) := cut b a x N = 0 ∧ ∀ j < N, 0 < cut b a x j

theorem cut_late (b a i : ℕ) : cut b a 0 i = 0 := by
  induction i with
  | zero => rfl
  | succ i ih => simp [cut_succ,ih]

theorem cut_less (q : 3^a < 2^b) (p : 0 < x) :
    (3^a*x)/2^b < x := by
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),mul_comm x]
  exact Nat.mul_lt_mul_of_pos_right q p

theorem cut_deadline (q : 3^a < 2^b) (l : x ≤ n) : cut b a x n = 0 := by
  induction n generalizing x with
  | zero => exact Nat.eq_zero_of_le_zero l
  | succ n ih =>
    by_cases p : 0 < x
    · exact ih ((Nat.lt_succ_iff.mp ((cut_less q p).trans_le l)))
    rw [show x=0 by omega,cut_late]

theorem exists_wordLength (q : 3^a < 2^b) (x : ℕ) : ∃ N, WordLength b a x N := by
  have g : ∃ n, cut b a x n = 0 := ⟨x,cut_deadline q le_rfl⟩
  exact ⟨Nat.find g,Nat.find_spec g,fun j l => Nat.pos_of_ne_zero (Nat.find_min g l)⟩

theorem WordLength.zero (len : WordLength b a x N) :
    cut b a x i = 0 ↔ N ≤ i := by
  constructor
  · intro h
    exact le_of_not_gt (fun g => (len.2 i g).ne' h)
  intro h
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [cut_add,len.1,cut_late]

theorem WordLength.unique (len : WordLength b a x N) (w : WordLength b a x n) :
    N=n := le_antisymm (len.zero.mp w.1) (w.zero.mp len.1)

theorem WordLength.suffix (len : WordLength b a x N) (q : 3^a < 2^b) (m : ℕ) :
    N ≤ m + cut b a x m := by
  apply len.zero.mp
  rw [cut_add]
  exact cut_deadline q le_rfl

theorem Reading.large_index (g : Reading b a H K x i h e)
    (len : WordLength b a x N) (r : N ≤ i) :
    orbit shortcut (b*i) x < 3^H*K := by
  have q := g.frame.eq
  rw [len.zero.mpr r,mul_zero,zero_add] at q
  have t := Nat.mul_le_mul_right K (Nat.pow_le_pow_right
    (show 0 < 3 by decide) g.frame.band)
  have s := g.frame.small.trans_le t
  rw [← q, two_mul,pow_add,mul_assoc] at s
  exact Nat.lt_of_mul_lt_mul_left s

theorem tail_before (len : WordLength b a x N) (q : 3^a < 2^b)
    (p : Reading b a H K x m h e) (u : c < b)
    (v : orbit shortcut (b*m+c) x = 4) :
    N ≤ m+3^H*2^(b+1) := by
  rw [shortcut_orbit_add] at v
  have r := Savings.time_bound (show Partners.Path c
    (oddSteps c (orbit shortcut (b*m) x)) (orbit shortcut (b*m) x) 4 from ⟨v,rfl⟩)
  have s : orbit shortcut (b*m) x ≤ 2^(b+1) := by
    apply r.trans
    rw [show (4:ℕ)=2^2 by rfl,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have f : cut b a x m ≤ 3^H*orbit shortcut (b*m) x := by
    rw [p.frame.eq]
    exact (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_add_right _ _)
  exact (len.suffix q m).trans (Nat.add_le_add_left
    (f.trans (Nat.mul_le_mul_left _ s)) _)

theorem tail_after (len : WordLength b a x N) (p : 0 < b)
    (bound : capacity b a H K) (iv : inverse b a H v)
    (u : stays b a H x m) (cl : Clock x t d) (l : b*m < t) :
    m ≤ N+3^H*K := by
  have g : (range (m-N)).card ≤ (range (3^H*K)).card := by
    apply card_le_card_of_injOn (fun i => orbit shortcut (b*(N+i)) x)
    · intro i hi
      have r := mem_range.mp hi
      rcases simulate bound iv x (N+i) with ⟨h,e,_,w⟩|⟨_,f⟩
      · exact mem_range.mpr (w.large_index len (by omega))
      exact (f (stays_mono u (by omega))).elim
    intro i hi j hj e
    have r := mem_range.mp hi
    have s := mem_range.mp hj
    have v := cl.simple
      (mem_range.mpr ((Nat.mul_le_mul_left b (by omega : N+i ≤ m)).trans_lt l))
      (mem_range.mpr ((Nat.mul_le_mul_left b (by omega : N+j ≤ m)).trans_lt l)) e
    exact Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left p v)
  rw [card_range,card_range] at g
  omega

end ConjectureLab.Collatz.Diagonal
