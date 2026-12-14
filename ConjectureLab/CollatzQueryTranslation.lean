module

public import ConjectureLab.CollatzQueryClasses
import Mathlib.Tactic.Positivity

/-!
# Translating both first-visit clocks

An exact translation also preserves the absence of a first visit.
The second component of the translation counts odd inputs. Add
the two components to get the shift in ordinary time.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Census

open Partners Delays

variable {x y z t d u j a b k i D : ℕ}

structure Translation (x y a b : ℕ) : Prop where
  reaches : ReachesOne step x ↔ ReachesOne step y
  forward : ∀ {t d}, Clock x t d → Clock y (t+a) (d+b)

theorem Translation.trans (h : Translation x y a b) (g : Translation y z k i) :
    Translation x z (a+k) (b+i) := by
  refine ⟨h.reaches.trans g.reaches,fun {t d} c => ?_⟩
  rw [← add_assoc,← add_assoc]
  exact g.forward (h.forward c)

theorem Translation.clocks (p : 0 < x) (h : Translation x y a b) :
    Clock y t d ↔ ∃ u j, Clock x u j ∧ t=u+a ∧ d=j+b := by
  constructor
  · intro c
    obtain ⟨u,j,f⟩ := exists_clock p (h.reaches.mpr ⟨_,c.first.2.1⟩)
    exact ⟨u,j,f,c.unique (h.forward f)⟩
  rintro ⟨_,_,c,rfl,rfl⟩
  exact h.forward c

theorem Translation.arrivals (p : 0 < x) (q : 0 < y) (h : Translation x y a b) :
    Arrival y D ↔ ∃ N, Arrival x N ∧ D=N+(a+b) := by
  constructor
  · intro w
    obtain ⟨t,d,c,rfl⟩ := (first_iff q).mp w
    obtain ⟨u,j,f,rfl,rfl⟩ := (h.clocks p).mp c
    exact ⟨u+j,f.first.2,by omega⟩
  rintro ⟨N,f,rfl⟩
  obtain ⟨t,d,c,rfl⟩ := (first_iff p).mp f
  rw [show t+d+(a+b) = t+a+(d+b) by omega]
  exact (h.forward c).first.2

theorem path_translation (p : 2 < y) (h : Path k i x y) : Translation y x k i := by
  refine ⟨(same_fate (mem.mpr h)).symm,fun {t d} c => ?_⟩
  match t with
  | 0 => have e : y = 1 := c.path.1; omega
  | 1 => have e : y = 2 := ends_even c.path.1; omega
  | t+2 =>
    have g := first_visit.mp (mem.mpr (h.join (mem.mp (first_visit.mpr c))))
    rwa [show t+2+k = k+t+2 by omega,add_comm d i]

theorem power_translation (k x : ℕ) : Translation x (2^k*x) k 0 := by
  refine ⟨(same_fate (mem.mpr (halves k x))).symm,fun {t d} c => ?_⟩
  have p := c.pos
  refine ⟨by positivity,?_,?_⟩
  · rw [add_zero,grow_scale,c.hit,pow_add,mul_comm]
  intro j l s e
  rw [grow_scale] at e
  obtain ⟨i,f⟩ := cancel_power e
  exact c.earlier _ l _ f

theorem odd_translation (p : 1 < x) (o : x%2=1) : Translation x (4*x+1) 2 0 := by
  have e : orbit shortcut 3 (4*x+1) = orbit shortcut 1 x := by
    simp only [orbit,shortcut,ite_eq_right (by omega : ¬(4*x+1)%2=0),
      ite_eq_right (by omega : ¬x%2=0)]
    split <;> split <;> omega
  exact ⟨⟨reachesOne_of_shortcut_meeting e,reachesOne_of_shortcut_meeting e.symm⟩,
    fun c => c.raise p o⟩

theorem Translation.double (p : 0 < x) (h : Translation x y a b) :
    Translation (2*x) (2*y) a b := by
  have f : Translation x (2*x) 1 0 := power_translation 1 x
  have g : Translation y (2*y) 1 0 := power_translation 1 y
  refine ⟨f.reaches.symm.trans (h.reaches.trans g.reaches),fun {t d} c => ?_⟩
  obtain ⟨u,j,q,rfl,rfl⟩ := (f.clocks p).mp c
  rw [show u+1+a=u+a+1 by omega]
  exact g.forward (h.forward q)

end ConjectureLab.Collatz.Census
