module

public import ConjectureLab.CollatzProgressionPartners
public import ConjectureLab.CollatzArrivalClasses
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Simultaneous first arrivals from every arithmetic progression

All moduli and all unit targets share the same additive
constant. Prescribing many starts per class costs six more
shortcuts and one odd input per additional bit of multiplicity.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Progressions
open Finset

noncomputable section

open Positions Frontier Partners Savings

variable {M t d k L b x y v X H : ℕ}

open Fusion

def Batch (M t d x k L b : ℕ) : Prop :=
  ∃ X, ∀ c, ∃ S : Finset ℕ, S.card=2^b ∧ ∀ y ∈ S,
    y ≡ c [MOD M] ∧ y/2^k=X ∧ 2^k*X < y ∧ First t d y x ∧
    2^L*(2^t*x) < 2^L*(3^d*y) + 2^t

theorem Batch.routes (h : ∀ x, ¬3 ∣ x → Batch M t d x k L b) :
    Routes M d t := by
  intro x u c
  obtain ⟨_,f⟩ := h x u
  obtain ⟨S,e,p⟩ := f c
  obtain ⟨y,hy⟩ := card_pos.mp (e.symm ▸ Nat.two_pow_pos b)
  exact ⟨_,(p y hy).2.2.2.1.1,(p y hy).1⟩

theorem batch_of_tight (pm : 0<M) (u : ¬3 ∣ x) (l : 2 ≤ L) (p : Tight d t)
    (lo : Progressions.depth M+b ≤ d) (room : allowance M+6*b ≤ k) :
    Batch M (k+t+L) d x k L b := by
  have px : 0 < x := by omega
  obtain ⟨z,w,a⟩ := p _ (scale_unit u L)
  have q : Near t d z (2^L*x) := ⟨w,a⟩
  have pz : 0 < z := by
    by_contra! v
    have m := image_of_path w
    rw [show z=0 by omega,zero_image] at m
    exact (Nat.mul_pos (Nat.two_pow_pos t) (Nat.mul_pos (Nat.two_pow_pos L) px)).ne m
  obtain ⟨X,g,f⟩ := box (n := 2^k*z) (Nat.mul_pos (Nat.two_pow_pos _) pz)
    pm (grow_scale d k z) lo room
  refine ⟨X,fun c => ?_⟩
  obtain ⟨S,e,h⟩ := f c
  refine ⟨S,e,fun y hy => ?_⟩
  obtain ⟨r,i,j,eq⟩ := h y hy
  have nz := Nat.mul_pos (Nat.two_pow_pos k) pz
  have hp := (q.pad k).replace nz eq ((Nat.mul_le_mul_left _ g).trans j.le)
  refine ⟨r,i,j,hp.first px l,?_⟩
  have A := Nat.mul_lt_mul_of_pos_left hp.2 (Nat.two_pow_pos L)
  rw [pow_add 2 (k+t)]
  linarith only [A]

theorem batch_uniform :
    ∃ K : ℕ, ∀ {M t d x k L b : ℕ}, 0<M → ¬3 ∣ x → 2 ≤ L →
      Progressions.depth M+b ≤ d → allowance M+6*b ≤ k →
      K+Routing.clock d+k+L ≤ t → Batch M t d x k L b := by
  obtain ⟨K,h⟩ := tight_uniform
  refine ⟨K,?_⟩
  intro M t d x k L b pm u l dep w hi
  have p : 0 < d := by unfold Progressions.depth at dep; omega
  have f := batch_of_tight pm u l (h p (show K+Routing.clock d ≤ t-(k+L) by omega)) dep w
  rwa [show k+(t-(k+L))+L=t by omega] at f

theorem batch_ordinary :
    ∃ K : ℕ, ∀ {M H d x k L b : ℕ}, 0<M → ¬3 ∣ x → 2 ≤ L →
      Progressions.depth M+b ≤ d → allowance M+6*b ≤ k →
      210*(K+k+L)+629*d ≤ 210*H →
      ∃ t, t+d=H ∧ Batch M t d x k L b := by
  obtain ⟨K,h⟩ := batch_uniform
  refine ⟨K,?_⟩
  intro M H d x k L b pm u l dep w hi
  exact ⟨H-d,by omega,h pm u l dep w (by unfold Routing.clock; omega)⟩

end
end Progressions
end ConjectureLab.Collatz
