module

public import ConjectureLab.CollatzHeightPeriods
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Scale dependence of high returns

The eleven possible count pairs disappear in stages as the common
floor increases. At and above 2^75 the same argument yields a spatial
separation bound for every segment, even if the endpoints are different.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns

open Periods

variable {x s k t d : ℕ}

theorem High.layers (h : High (2^71) x k) (p : 0 < k) (w : k ≤ 10^12)
    (e : orbit step k x = x) :
    ∃ i j : ℕ, 1 ≤ i ∧ i ≤ 5 ∧ i ≤ 2*j ∧ j ≤ i ∧
      k = 169239080334*i+17026679261*j ∧
      counts k x = (103768467013*i+10439860591*j,65470613321*i+6586818670*j) ∧
      (High ((4*2^71+2)/3) x k → j < i) ∧
      (High (2^73) x k → 5*j ≤ 3*i) ∧
      (High (2^74) x k → 2*j = i) := by
  obtain ⟨i,j,a,b,l,r,z,c⟩ := h.refined_period p w e
  have f := (cost_box (i:=i) (j:=j) rfl rfl).1
  have pos : (1:ℝ) ≤ i := by exact_mod_cast a
  refine ⟨i,j,a,b,l,r,z,c,?_,?_,?_⟩
  · intro v
    have u := v.return_upper (by decide) c e
    norm_num at u
    have y : (j:ℝ) < i := by linarith only [pos,u,f]
    exact_mod_cast y
  · intro v
    have u := v.return_upper (by decide) c e
    push_cast at u
    have y : 3*(j:ℝ) < 2*i := by linarith only [pos,u,f]
    have m : 3*j < 2*i := by exact_mod_cast y
    omega
  intro v
  have u := v.return_upper (by decide) c e
  push_cast at u
  have y : 5*(j:ℝ) < 3*i := by linarith only [pos,u,f]
  have m : 5*j < 3*i := by exact_mod_cast y
  omega

private theorem rescale (h : High (s*2^75) x k) (v : 0 < s)
    (c : counts k x = (t,d)) (l : orbit step k x ≤ x+s*842636283)
    (u : x ≤ orbit step k x+s*842636283) :
    -(842636283:ℝ) ≤ 2^75*gap t d ∧
    2^75*gap t d ≤ 842636283+(d:ℝ)/3 ∧
    3*2^75*gap t d ≤ 3*842636283+7222/10000*d+185 := by
  have m : 2^71 ≤ s*2^75 := by omega
  obtain ⟨a,b⟩ := h.strip (by omega) c l u
  have g := h.near_upper m c u
  push_cast at a b g
  have p : (0:ℝ) < s := by exact_mod_cast v
  have q : (1:ℝ) ≤ s := by exact_mod_cast v
  refine ⟨le_of_mul_le_mul_left ?_ p,le_of_mul_le_mul_left ?_ p,le_of_mul_le_mul_left ?_ p⟩
  · linarith only [a]
  · linarith only [b,mul_le_mul_of_nonneg_right q (Nat.cast_nonneg (α:=ℝ) d)]
  linarith only [g,q,mul_le_mul_of_nonneg_right q (Nat.cast_nonneg (α:=ℝ) d)]

/-- Any two values at positive time distance up to a trillion ordinary
steps, provided all the intervening values satisfy the same floor. -/
theorem High.trillion (h : High (s*2^75) x k) (v : 0 < s) (p : 0 < k) (w : k ≤ 10^12) :
    x+s*842636283 < orbit step k x ∨ orbit step k x+s*842636283 < x := by
  by_contra! e
  obtain ⟨t,d,c⟩ : ∃ t d, counts k x = (t,d) := ⟨_,_,rfl⟩
  obtain ⟨a,b,u⟩ := rescale h v c e.1 e.2
  have q : ∃ i j : ℕ, 0 < i ∧ 0 < j ∧
      t = 103768467013*i + 10439860591*j ∧ d = 65470613321*i + 6586818670*j := by
    apply cone (H:=2^75) (r:=842636283) (by push_cast; linarith only [a])
      (by push_cast; linarith only [b])
      (by rwa [← duration c])
    · push_cast
      linarith only [basis_cost.2.1]
    push_cast
    linarith only [basis_cost.2.2.1]
  obtain ⟨i,j,_,y,r,z⟩ := q
  have m : i ≤ 5 := by have := duration c; norm_num at w; omega
  have pos : (1:ℝ) ≤ j := by exact_mod_cast y
  obtain ⟨g,f⟩ := cost_box r z
  have l : 4*(i:ℝ) ≤ 9*j := by linarith only [a,f,pos]
  have t₁ : 4*i ≤ 9*j := by exact_mod_cast l
  have t₂ : (i:ℝ) ≤ 2*j := by exact_mod_cast (show i ≤ 2*j by omega)
  rw [z] at u g
  push_cast at u
  linarith only [g,u,t₂,pos]

end ConjectureLab.Collatz.Returns
