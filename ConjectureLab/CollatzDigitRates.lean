module

public import ConjectureLab.CollatzDigitSpeed
public import ConjectureLab.CollatzDigitSparse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Clock residues at the same logarithmic speeds

Before applying a fixed inverse route, multiply the target by a fixed
power of two. This pays for the route without increasing either rate.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Digit
open Finset Real Fusion Partners
open scoped Classical
noncomputable section

variable {σ : Type*} {s : ℕ → σ} {c : σ}
variable {A D a₀ d₀ : ℝ} {x y z J K L m r u : ℕ}

private theorem adjust (a t : ℕ) (h : a < m) :
    ∃ e < m, ∀ i, i%m = e → (i+t)%m = a := by
  have p : 0 < m := by omega
  refine ⟨(a+(m-1)*t)%m,Nat.mod_lt _ p,fun i g => ?_⟩
  rw [← Nat.mod_add_mod,g,Nat.mod_add_mod,add_assoc,← Nat.succ_mul,
    show (m-1).succ=m by omega,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]

private theorem first_halves (p : 0 < z) (J : ℕ) : First J 0 (2^J*z) z := by
  have h := halves J z
  refine ⟨h,?_,?_⟩
  · rw [← h.2,Periods.expand,h.1]
  rw [← h.2]
  exact expand_above (fun _ e => down_to p e)

private theorem offset (K : ℕ) (h : 1 < a₀*log 2) (d : 0 < d₀) :
    ∃ J : ℕ, ∀ A ≥ a₀, ∀ D ≥ d₀,
      (K:ℝ)+J ≤ A*(J*log 2) ∧ (K:ℝ) ≤ D*(J*log 2) := by
  have p : 0 < log 2 := log_pos (by norm_num)
  obtain ⟨J,v⟩ := exists_nat_gt (max ((K:ℝ)/(a₀*log 2-1)) ((K:ℝ)/(d₀*log 2)))
  obtain ⟨l,w⟩ := max_lt_iff.mp v
  have y := (div_lt_iff₀ (sub_pos.mpr h)).mp l
  have f := (div_lt_iff₀ (mul_pos d p)).mp w
  refine ⟨J,fun A ha D hd => ?_⟩
  have g : 0 ≤ (J:ℝ)*log 2 := by positivity
  constructor
  · linarith only [y,mul_le_mul_of_nonneg_right ha g]
  linarith only [f,mul_le_mul_of_nonneg_right hd g]

private theorem scale_log (p : 0 < z) (h : 2^J*z < y) :
    J*log 2 + log z ≤ log y := by
  have g : (2:ℝ)^J*z ≤ y := by exact_mod_cast h.le
  have f := log_le_log (by positivity) g
  rwa [log_mul (by positivity) (by positivity),log_pow] at f

def fastHits (s : ℕ → σ) (c : σ) (m r u : ℕ) (A D : ℝ) (X : ℕ) : Finset ℕ :=
  (hits s c m r u X).filter (Fast A D)

private theorem attach (p : Universal s c m K) (v : ¬3 ∣ z) (q : Fast A D z)
    (ha : 0 < A) (hd : 0 < D) (k : (K:ℝ)+J ≤ A*(J*log 2)) (g : (K:ℝ) ≤ D*(J*log 2))
    (hr : r < m) (hu : u < m) :
    ∃ y, 0 < y ∧ y ≤ K*2^J*z ∧ s y = c ∧ Label m r u y ∧ Fast A D y ∧
      ∃ l ≤ K+J, orbit step l y = z := by
  have z₀ : 0 < z := by omega
  have e : ¬3 ∣ 2^J := fun h =>
    (show ¬3 ∣ 2 by decide) (Nat.prime_three.dvd_of_dvd_pow h)
  have vz : ¬3 ∣ 2^J*z := fun h => ((Nat.prime_three.dvd_mul).mp h).elim e v
  obtain ⟨i,j,w,x₁,x₂⟩ := q
  obtain ⟨a,va,ea⟩ := adjust r (J+i) hr
  obtain ⟨b,vb,eb⟩ := adjust u (0+j) hu
  obtain ⟨y,t,d,f,h,o,_,l,s₁,s₂,v₁⟩ := p _ vz a va b vb
  have q₀ := first_halves z₀ J
  have w₁ := append_first v₁ (append_first q₀ w z₀) (by positivity)
  have t₁ : (t:ℝ)+d ≤ K := by exact_mod_cast l
  have t₂ : (d:ℝ) ≤ K := by exact_mod_cast (show d ≤ K by omega)
  have u₀ := scale_log z₀ h
  refine ⟨y,by omega,by rwa [mul_assoc],f,⟨_,_,w₁,ea t s₁,eb d s₂⟩,
    ⟨_,_,w₁,?_,?_⟩,t+d+J,by omega,?_⟩
  · push_cast
    linarith only [t₁,k,x₁,mul_le_mul_of_nonneg_left u₀ ha.le]
  · push_cast
    linarith only [t₂,g,x₂,mul_le_mul_of_nonneg_left u₀ hd.le]
  have w₂ : Partners.Path (t+J) (d+0) y z := v₁.1.join q₀.1
  rw [show t+d+J=t+J+(d+0) by omega,← w₂.2,Periods.expand,w₂.1]

private theorem fast_count (p : Universal s c m K)
    (ha : 0 < A) (hd : 0 < D) (k : (K:ℝ)+J ≤ A*(J*log 2)) (g : (K:ℝ) ≤ D*(J*log 2))
    (hr : r < m) (hu : u < m) (X : ℕ) :
    (fastUnits A D X).card ≤
      (K+J+1)*(fastHits s c m r u A D (K*2^J*X)).card := by
  let F := range (K+J+1) ×ˢ fastHits s c m r u A D (K*2^J*X)
  have b : fastUnits A D X ⊆ F.image (fun w => orbit step w.1 w.2) := by
    intro z h
    obtain ⟨v,q⟩ := mem_filter.mp h
    obtain ⟨x,z₀⟩ := mem_units.mp v
    obtain ⟨_,l,_⟩ := mem_basin.mp x
    obtain ⟨y,m₁,m₂,o,w,t,i,f,e⟩ := attach p z₀ q ha hd k g hr hu
    exact mem_image.mpr ⟨(i,y),mem_product.mpr ⟨mem_range.mpr (by omega),
      mem_filter.mpr ⟨mem_hits.mpr ⟨m₁,m₂.trans (Nat.mul_le_mul_left _ l),o,w⟩,t⟩⟩,e⟩
  simpa only [F,card_product,card_range] using (card_le_card b).trans card_image_le

/-- Uniform comparison for both time caps. The constants M and L are
chosen before the rates A,D above the given thresholds and before the
residue pair. A lower-density estimate can be supplied separately. -/
theorem Recurrent.rates (q : Recurrent s c) (hm : 0 < m) (h : 1 < a₀*log 2) (v : 0 < d₀) :
    ∃ M > 0, ∃ L > 0, ∀ A ≥ a₀, ∀ D ≥ d₀, ∀ r < m, ∀ u < m, ∀ X,
      (fast A D X).card ≤ M*(fastHits s c m r u A D (L*X)).card := by
  obtain ⟨K,hk,p⟩ := q.universal hm
  obtain ⟨J,f⟩ := offset K h v
  refine ⟨2*(K+J+1),by positivity,K*2^J*5,by positivity,?_⟩
  intro A ha D hd r hr u hu X
  have a := h.trans_le (mul_le_mul_of_nonneg_right ha (log_pos (by norm_num)).le)
  have a₁ := pos_of_mul_pos_left (lt_trans zero_lt_one a) (log_pos (by norm_num)).le
  have d := v.trans_le hd
  obtain ⟨k,g⟩ := f A ha D hd
  have t := fast_count p a₁ d k g hr hu (5*X)
  simpa only [mul_assoc] using (fast_bound a d.le X).trans (Nat.mul_le_mul_left 2 t)

end
end ConjectureLab.Collatz.Digit
