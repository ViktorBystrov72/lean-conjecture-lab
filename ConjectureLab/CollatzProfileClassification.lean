module

public import ConjectureLab.CollatzProfileSamples
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classification of all positive limits at arbitrary depths
-/

@[expose] public section
namespace ConjectureLab.Collatz.Profiles

open Finset Filter Partners Frontier Savings Spectrum DyadicMin Increments InverseMass Periods
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

variable {l : ℝ}

theorem LimitValue.locate (h : LimitValue l) (b : 2600*(243/256:ℝ)^k < l) :
    ∃ n ∈ range (2*32^k), ¬3 ∣ n ∧ InjectiveOrbit n ∧
      (l = summit n ∨ ∃ c, l = profile n c) := by
  obtain ⟨Y,D,high,q,f⟩ := h
  obtain ⟨B,g⟩ := large_sources k
  have r : ∀ᶠ i in atTop, ∃ n ∈ range (2*32^k), ¬3 ∣ n ∧ InjectiveOrbit n ∧
      ∃ t, orbit shortcut t n = Y i := by
    filter_upwards [high.eventually (eventually_ge_atTop B),f.eventually (lt_mem_nhds b)]
      with i m a
    have u : ¬3 ∣ Y i := by
      intro w
      rw [portion,ite_eq_left w] at a
      exact a.not_ge (by positivity)
    exact g _ m u (q i) (a.trans_le (portion_le _ u))
  obtain ⟨n,v,z⟩ := (frequently_exists_finset _).mp r.frequently
  obtain ⟨_,u,a,_⟩ := z.exists
  refine ⟨n,v,u,a,?_⟩
  by_cases e : l = summit n
  · exact Or.inl e
  obtain ⟨j,I,t,w,y⟩ := sample_times high (z.mono fun _ r => r.2.2)
  have h' : Tendsto (fun i => portion (D (j i)) (orbit shortcut (I i) n)) atTop (nhds l) := by
    simpa only [Function.comp_def,y] using f.comp t
  obtain ⟨i,i'⟩ := (isolated_limit (by omega : 0 < n) a w (lt_trans (by positivity) b) e h').exists
  exact Or.inr ⟨_,i'.symm⟩

theorem classification :
    LimitValue l ↔ l = 0 ∨ ∃ n, 0 < n ∧ InjectiveOrbit n ∧
      (l = summit n ∨ ∃ c, l = profile n c) := by
  constructor
  · intro h
    rcases h.nonneg.eq_or_lt with e|e
    · exact Or.inl e.symm
    obtain ⟨_,r⟩ := choose_floor e
    obtain ⟨n,_,u,a,b⟩ := h.locate r
    exact Or.inr ⟨n,by omega,a,b⟩
  rintro (rfl|⟨n,p,a,rfl|⟨c,rfl⟩⟩)
  · exact zero_value
  · exact of_summit p a
  exact of_profile p a c

theorem marks :
    LimitValue l ↔ l = 0 ∨ (∃ n, 0 < n ∧ InjectiveOrbit n ∧ l = summit n) ∨
      ∃ x, ¬2 ∣ x ∧ Bottom x ∧ InjectiveOrbit x ∧ l = mark x := by
  rw [classification]
  constructor
  · rintro (h|⟨n,p,a,h|⟨c,rfl⟩⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨n,p,a,h⟩)
    have s := source_spec p c
    exact Or.inr (Or.inr ⟨_,s.odd,s.bottom,s.align.injective a,rfl⟩)
  rintro (h|⟨n,p,a,h⟩|⟨x,o,b,a,rfl⟩)
  · exact Or.inl h
  · exact Or.inr ⟨n,p,a,Or.inl h⟩
  exact Or.inr ⟨x,by omega,a,Or.inr ⟨0,by rw [profile,source_self o b]⟩⟩

end
end ConjectureLab.Collatz.Profiles
