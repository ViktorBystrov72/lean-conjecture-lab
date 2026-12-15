module

public import ConjectureLab.CollatzTritRouting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A uniform proportion in each late first-arrival layer
-/

@[expose] public section
namespace ConjectureLab.Collatz.LeadTrit

open Filter Finset Delays Rounding

noncomputable section

variable {x y t d s i k m n : ℕ}

open Partners Census

variable {M D : ℕ}

theorem prescribed_clocks (p : 0 < M) (R L z : ℕ) :
    ∃ C : ℕ, ∀ m D : ℕ, C+9*m ≤ D →
      ∃ t d b : ℕ, t+d = D ∧ ∃ S : Finset ℕ, 2^m ≤ S.card ∧ Apart L S ∧
        ∀ x ∈ S, x ≡ R [MOD M] ∧ ∀ i ≤ L, (x+i)/3^b = z ∧ Clock (x+i) t d := by
  obtain ⟨C,h⟩ := prescribed p R L z
  refine ⟨C+2,fun m D g => ?_⟩
  obtain ⟨t,d,b,e,S,c,w,u⟩ := h m (D-2) (by omega) 4 (by decide)
  refine ⟨t+2,d,b,by omega,S,c,w,fun x hx => ⟨(u x hx).1,fun i hi => ?_⟩⟩
  obtain ⟨a,q⟩ := (u x hx).2 i hi
  exact ⟨a,first_visit.mp (mem.mpr q)⟩

/-- One common ordinary length works simultaneously for all unit targets. -/
theorem prepend (p : 0 < M) (R L z : ℕ) :
    ∃ C, ∀ y : ℕ, ¬3 ∣ y → ∃ x b t d : ℕ, t+d = C ∧
      x ≡ R [MOD M] ∧ ∀ i ≤ L, (x+i)/3^b = z ∧ Path t d (x+i) y := by
  obtain ⟨C,h⟩ := prescribed p R L z
  refine ⟨C,fun y u => ?_⟩
  obtain ⟨t,d,b,e,S,c,_,f⟩ := h 0 C le_rfl y u
  obtain ⟨x,hx⟩ := card_pos.mp (by simpa using c : 0 < S.card)
  exact ⟨x,b,t,d,e,f _ hx⟩

theorem proportion (p : 0 < M) (R L z : ℕ) :
    ∃ J, ∀ D ≥ J, ∃ S : Finset ℕ, (layer D).card ≤ 2^J*S.card ∧ Apart L S ∧
      ∀ x ∈ S, x ≡ R [MOD M] ∧ ∃ b, ∀ i ≤ L, (x+i)/3^b = z ∧ x+i ∈ layer D := by
  classical
  obtain ⟨C,h⟩ := prepend p R L z
  refine ⟨9+C,fun D l => ?_⟩
  let A := D-(9+C)
  have e : D = A+(9+C) := by unfold A; omega
  let T := primeLayer (A+9)
  have u (y : ℕ) (hy : y ∈ T) := h y (mem_prime.mp hy).2
  choose! f b t d ht hr hf using u
  have g (y : ℕ) (hy : y ∈ T) (i : ℕ) (hi : i ≤ L) : orbit step C (f y+i) = y := by
    have w := (hf y hy i hi).2
    rw [← ht y hy,← w.2,Periods.expand,w.1]
  have inj : Set.InjOn f T := by
    intro y hy v hv a
    exact (g y hy 0 (by omega)).symm.trans (by rw [a]; exact g v hv 0 (by omega))
  refine ⟨T.image f,?_,?_,?_⟩
  · rw [card_image_of_injOn inj,e]
    exact (layer_upper _ _).trans (Nat.mul_le_mul_left _ (unit_cover A))
  · intro X hX Y hY i hi j hj a
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hX
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hY
    exact congrArg f ((g y hy i hi).symm.trans (by rw [a]; exact g v hv j hj))
  intro X hX
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hX
  refine ⟨hr y hy,b y,fun i hi => ⟨(hf y hy i hi).1,?_⟩⟩
  have a : y ∈ layer (A+7+2) := (mem_prime.mp hy).1
  have w := layer_prepend a (hf y hy i hi).2
  rw [ht y hy,show A+7+2+C = D by omega] at w
  exact w

end
end ConjectureLab.Collatz.LeadTrit
