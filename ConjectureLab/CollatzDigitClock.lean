module

public import ConjectureLab.CollatzDigitLength
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The exact time from word length and a finite correction -/

@[expose] public section
namespace ConjectureLab.Collatz.Diagonal

open Partners Delays Finset

variable {H K x y z i j h h' e e' n w a b u d v r X Y m N t c D : ℕ}

def recover (H h e X : ℕ) := (3^h*X+e)/3^H

theorem Reading.recover (p : Reading b a H K x i h e) :
    recover H h e (cut b a x i) = orbit shortcut (b*i) x := by
  rw [Diagonal.recover,← p.frame.eq,Nat.mul_div_cancel_left _ (by positivity)]

/-- The final incomplete block has strictly fewer than b steps. -/
def finish (b a H v x m c D : ℕ) : Prop :=
  c < b ∧ ∃ h e, run b a H v x m = some (h,e) ∧
    let z := recover H h e (cut b a x m)
    orbit shortcut c z = 4 ∧ H+D = (a+b)*m + c+2+h+oddSteps c z

theorem finish_iff (p : 0 < x) (bound : capacity b a H K) (iv : inverse b a H v) :
    finish b a H v x m c D ↔
      c < b ∧ stays b a H x m ∧ ∃ d, Clock x (b*m+c+2) d ∧ D=b*m+c+2+d := by
  constructor
  · rintro ⟨l,h,e,g,t,s⟩
    have q := (run_iff bound iv).mp g
    rw [q.recover,← shortcut_orbit_add] at t
    rw [q.recover,add_mul] at s
    have f := q.count
    refine ⟨l,q.within,oddSteps (b*m+c) x,from_four p ⟨t,rfl⟩,?_⟩
    rw [oddSteps_add]
    omega
  rintro ⟨l,u,d,q,s⟩
  rcases simulate bound iv x m with ⟨h,e,f,g⟩|⟨_,r⟩
  · have t : Partners.Path (b*m+c) d x 4 := by
      simpa only [Nat.add_sub_cancel,Nat.add_sub_cancel_left,show (2:ℕ)^2=4 by rfl]
        using q.last_even
    have y := t.2
    rw [oddSteps_add] at y
    have a' := g.count
    refine ⟨l,h,e,f,?_⟩
    dsimp only
    rw [g.recover,← shortcut_orbit_add,add_mul]
    exact ⟨t.1,by omega⟩
  exact (r u).elim

theorem finish.arrival (g : finish b a H v x m c D)
    (p : 0 < x) (bound : capacity b a H K) (iv : inverse b a H v) :
    Arrival x D := by
  obtain ⟨_,_,d,l,rfl⟩ := (finish_iff p bound iv).mp g
  exact l.first.2

theorem finish.bounds (g : finish b a H v x m c D)
    (p : 0 < x) (q : 3^a < 2^b) (bound : capacity b a H K)
    (iv : inverse b a H v) (len : WordLength b a x N) :
    N ≤ m+3^H*2^(b+1) ∧ m ≤ N+3^H*K := by
  obtain ⟨l,u,d,cl,_⟩ := (finish_iff p bound iv).mp g
  obtain ⟨_,h,e,f,r,_⟩ := g
  have t := (run_iff bound iv).mp f
  rw [t.recover,← shortcut_orbit_add] at r
  exact ⟨tail_before len q t l r,tail_after len (by omega) bound iv u cl (by omega)⟩

/-- Correction to a linear function of the length. Its arguments are
bounded by constants depending only on the machine parameters. -/
theorem finish.correction (g : finish b a H v x m c D)
    (p : 0 < x) (q : 3^a < 2^b) (bound : capacity b a H K)
    (iv : inverse b a H v) (len : WordLength b a x N) :
    ∃ h u : ℕ, ∃ r : ℤ,
      h ≤ 2*H ∧ u ≤ c ∧ c < b ∧
      -(↑(3^H*2^(b+1) : ℕ) : ℤ) ≤ r ∧ r ≤ ↑(3^H*K : ℕ) ∧
      (D:ℤ) = ↑(a+b : ℕ)*N + (↑(a+b : ℕ)*r + c + 2 + h + u - H) := by
  obtain ⟨l,s⟩ := g.bounds p q bound iv len
  obtain ⟨f,h,e,t,_,y⟩ := g
  have r := ((run_iff bound iv).mp t).frame.band
  let z := recover H h e (cut b a x m)
  refine ⟨h,oddSteps c z,(m:ℤ)-N,r,oddSteps_le _ _,f,by omega,by omega,?_⟩
  have h₁ : (H:ℤ)+D = ↑(a+b : ℕ)*m + c+2+h+oddSteps c z := by exact_mod_cast y
  rw [mul_sub]
  omega

/-- The test examines a bounded number of offsets and short tails. -/
def forecast (b a H K v x N D : ℕ) : Prop :=
  ∃ m c, N ≤ m+3^H*2^(b+1) ∧ m ≤ N+3^H*K ∧ finish b a H v x m c D

theorem forecast_iff (p : 0 < x) (q : 3^a < 2^b) (bound : capacity b a H K)
    (iv : inverse b a H v) (len : WordLength b a x N) :
    forecast b a H K v x N D ↔
      ∃ m c d, c < b ∧ stays b a H x m ∧ Clock x (b*m+c+2) d ∧ D=b*m+c+2+d := by
  constructor
  · rintro ⟨m,c,_,_,g⟩
    obtain ⟨l,u,d,t,s⟩ := (finish_iff p bound iv).mp g
    exact ⟨m,c,d,l,u,t,s⟩
  rintro ⟨m,c,d,l,u,t,s⟩
  have g := (finish_iff (D:=D) p bound iv).mpr ⟨l,u,d,t,s⟩
  have w := g.bounds p q bound iv len
  exact ⟨m,c,w.1,w.2,g⟩

end ConjectureLab.Collatz.Diagonal
