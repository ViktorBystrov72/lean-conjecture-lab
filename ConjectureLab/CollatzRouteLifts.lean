module

public import ConjectureLab.CollatzRouteOrthogonal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The fibers of one reverse step on active frequencies
-/

@[expose] public section
namespace ConjectureLab.Collatz.Route

open Finset
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t : ℕ} {a : Bool} {w v : List Bool}

open Real

open Mixing
open scoped ComplexConjugate

theorem parent_iff (q : y < 27^n) (x : ℕ) (c : Bool) :
    parent (n+1) x c = y ↔ x ≡ 2^span c*y [MOD 27^n] := by
  have l := parent_eq (n+1) x c
  rw [Nat.succ_sub_one] at l
  constructor
  · intro h
    rw [← h]
    exact l.symm
  intro h
  have p := Nat.ModEq.cancel_left_of_coprime (cop n (span c)) (l.trans h)
  exact p.eq_of_lt_of_lt (parent_lt _ _ _) q

theorem residues {d u m : ℕ} (l : u < m) :
    {x ∈ range (m*d) | x % m = u} = (range d).image (fun i => u+m*i) := by
  ext x
  simp only [mem_filter,mem_range,mem_image]
  constructor
  · rintro ⟨h,rfl⟩
    exact ⟨x/m,(Nat.div_lt_iff_lt_mul (by omega)).mpr (by rwa [mul_comm]),Nat.mod_add_div _ _⟩
  rintro ⟨i,h,rfl⟩
  have g := Nat.mul_le_mul_left m h
  rw [Nat.mul_succ] at g
  exact ⟨by omega,by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l]⟩

theorem parent_fiber (l : b ≤ n) (g : y ∈ active b n) (c : Bool) :
    {x ∈ active b (n+1) | parent (n+1) x c = y} =
      (range 27).image (fun i => (2^span c*y)%27^n+27^n*i) := by
  rw [← residues (Nat.mod_lt _ (by positivity : 0 < (27:ℕ)^n))]
  ext x
  rw [mem_filter,mem_active,parent_iff (mem_active.mp g).1,mem_filter,mem_range,pow_succ]
  constructor
  · rintro ⟨⟨p,_⟩,h⟩
    exact ⟨p,h⟩
  rintro ⟨p,h⟩
  have e : x ≡ 2^span c*y [MOD 27^n] := h
  refine ⟨⟨p,fun q => ?_⟩,e⟩
  have u := (e.dvd_iff (pow_dvd_pow 27 l)).mp q
  exact (mem_active.mp g).2 ((cop b (span c)).dvd_of_dvd_mul_left u)

theorem conserve (l : b < n) (c : Bool) (f : ℕ → ℝ) :
    (∑ x ∈ active b n, amplitude n x ^ 2 * f (parent n x c)) =
      ∑ y ∈ active b (n-1), f y := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let g := fun x => parent (m+1) x c
  have h : ∀ x ∈ active b (m+1), g x ∈ active b m := fun x hx => parent_active l hx c
  rw [← sum_fiberwise_of_maps_to h (fun x => amplitude (m+1) x^2*f (parent (m+1) x c))]
  apply sum_congr rfl
  intro y hy
  calc
    _ = (∑ x ∈ {x ∈ active b (m+1) | parent (m+1) x c = y}, amplitude (m+1) x ^ 2)*f y := by
      rw [sum_mul]
      exact sum_congr rfl (fun x hx => by rw [show parent (m+1) x c = y from (mem_filter.mp hx).2])
    _ = f y := by
      rw [parent_fiber (by omega) hy,sum_image,lift_sum,one_mul]
      intro i _ j _ e
      exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (27:ℕ)^m) (Nat.add_left_cancel e)

def fourier : Kernel :=
  ⟨fun n x => amplitude n x ^ 2,fun _ _ => sq_nonneg _,
    fun _ _ => pow_le_one₀ (amp_low _ _) (amp_high _ _),conserve⟩

end
end ConjectureLab.Collatz.Route
