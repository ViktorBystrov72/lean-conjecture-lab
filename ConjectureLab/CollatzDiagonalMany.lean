module

public import ConjectureLab.CollatzDiagonalCount
public import ConjectureLab.CollatzDigitResult
public import ConjectureLab.CollatzLinearRouteWindows
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Many diagonal inputs at each admissible rational frequency

This consequence uses the fixed-clock inverse routing theorem. No
analytic counting estimate or assumption on verified starting values
is required.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Diagonal

open Partners Positions Delays Finset

variable {x y z a b m n i j k L K H d v w t : ℕ}

theorem route_margin (l : 500000 ≤ a) (s : 419*a ≤ 210*b) :
    3^a + 2^Route.precision a ≤ 2^b := by
  have f : 3^a ≤ 2^(5*((a+2)/3)) := by
    apply (Nat.pow_le_pow_right (show 0 < 3 by decide)
      (show a ≤ 3*((a+2)/3) by omega)).trans
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (show (3:ℕ)^3 ≤ 2^5 by decide) _
  have g := Nat.pow_le_pow_right (show 0 < 2 by decide)
    (show 5*((a+2)/3)+1 ≤ b by omega)
  have h := Nat.pow_le_pow_right (show 0 < 2 by decide)
    (show Route.precision a+1 ≤ b by unfold Route.precision Routing.clock; omega)
  rw [pow_succ] at g h
  omega

theorem routed_block (l : 500000 ≤ a) (s : 419*a ≤ 210*b)
    (r : Route.Window a b y x) (g : Fusion.First b a x y) :
    block b a x y := by
  obtain ⟨w,q,e⟩ := of_path g.1
  refine ⟨w,q,?_,e⟩
  have := route_margin l s
  have := r.2
  omega

theorem routed_count (l : 500000 ≤ a) (s : 419*a ≤ 210*b)
    (h : Route.Windows 1 a b y 0) : 2^(a/165) ≤ (units (parents b a y)).card := by
  classical
  obtain ⟨S,c,r,g⟩ := h
  have pick (x : ℕ) (_hx : x ∈ S) : ∃ i ≤ 1, ¬3 ∣ (x+i) := by
    by_cases k : 3 ∣ x
    · exact ⟨1,le_rfl,by omega⟩
    · exact ⟨0,by decide,by omega⟩
  choose! f w using pick
  apply c.trans
  apply card_le_card_of_injOn (fun x => x+f x)
  · intro x hx
    obtain ⟨p,t⟩ := (g x hx).2 (f x) (show f x < 2^1 by have := (w x hx).1; omega)
    rw [SetLike.mem_coe,units,mem_filter,mem_parents]
    exact ⟨routed_block l s p t,(w x hx).2⟩
  intro x hx z hz e
  exact r x hx z hz (f x) (w x hx).1 (f z) (w z hz).1 e

theorem many_sources :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ a b : ℕ, C ≤ a → 419*a ≤ 210*b →
      ∀ n : ℕ, 2^(a/165*n) ≤ (units (sources b a n)).card := by
  obtain ⟨C,c,w⟩ := LinearRoute.windows
  refine ⟨C+500000,by omega,fun a b l s n => ?_⟩
  rw [pow_mul]
  apply count_lower
  intro y f
  exact routed_count (by omega) s (w 1 a b (by decide) (by omega)
    (by unfold Route.early Routing.clock; omega) y f 0 (by decide))

theorem coarse_count (g : chain (b*w) (a*w) x n y) (l : i ≤ n) :
    oddSteps (b*(w*i)) x = a*(w*i) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  obtain ⟨_,p,_⟩ := chain_add.mp g
  rw [← mul_assoc,← mul_assoc]
  exact p.path.2

theorem odd_count_mono (l : i ≤ j) (x : ℕ) : oddSteps i x ≤ oddSteps j x := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [oddSteps_add]
  exact Nat.le_add_right _ _

theorem coarse_stays (g : chain (b*w) (a*w) x n y) (p : 0 < w) :
    stays b a (a*w) x (w*n) := by
  intro i l
  let j := i/w
  have jn : j ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ p
    exact (Nat.mul_div_le i w).trans l
  have ji : w*j ≤ i := Nat.mul_div_le i w
  have v := odd_count_mono (Nat.mul_le_mul_left b ji) x
  rw [coarse_count g jn] at v
  have hj : i ≤ w*(j+1) := by
    have u := Nat.lt_div_mul_add (a:=i) p
    rw [Nat.mul_succ,Nat.mul_comm w j]
    exact u.le
  have k := Nat.mul_le_mul_left a hj
  have m := Nat.mul_le_mul_left a ji
  have t : oddSteps (b*i) x ≤ a*(w*(j+1)) := by
    rcases eq_or_lt_of_le jn with h|h
    · rw [h]
      apply (odd_count_mono (Nat.mul_le_mul_left b l) x).trans
      rw [coarse_count g le_rfl]
      exact Nat.mul_le_mul_left a (Nat.mul_le_mul_left w (Nat.le_succ n))
    have t := odd_count_mono (Nat.mul_le_mul_left b hj) x
    rwa [coarse_count g h] at t
  rw [Nat.mul_succ, Nat.mul_add] at k t
  omega

theorem grouped_forecast (s : success (b*w) (a*w) x n) (p : 0 < w)
    (q : 3^a < 2^b) (cap : capacity b a (a*w) K)
    (iv : inverse b a (a*w) v)
    (l : 3^a*Nat.clog 2 (x+1) + 3^(a*w)*K ≤ 2^j) :
    wordForecast b a (a*w) K v (parallel b a (2^b-1) j x 0).2 ((b*w+a*w)*n+2) := by
  have pos := s.clock.pos
  have pb : 0 < b := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at q
    have : 0 < 3^a := by positivity
    omega
  apply (parallel_forecast_iff pos q cap iv (cheap_rows q) l).mpr
  refine ⟨w*n,0,a*w*n,pb,coarse_stays ((success_iff pos).mp s) p,?_,by ring⟩
  rw [Nat.add_zero,← mul_assoc]
  exact s.clock

end ConjectureLab.Collatz.Diagonal
