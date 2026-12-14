module

public import ConjectureLab.CollatzQueryProportion

/-!
# Intervals occupying a positive fraction of every late layer

Two different uniform statements follow from the same prefix. In the
first one all intervals have the same two clock readings. In the second
one the number of disjoint intervals is at least the size of an entire
earlier layer, but only the ordinary time is common to all intervals.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Census

noncomputable section

open Finset Frontier Partners Delays

variable {s n a k b L D m : ℕ}

theorem common_clocks (l : a < 2^s) (r : Fusion.Run s a L)
    (g : s+oddSteps s a+3+period (oddSteps s a+n)+7*m ≤ D) (b : ℕ) :
    ∃ t d, D = t+d ∧ d = oddSteps s a+1+m ∧
      ∃ S : Finset ℕ, S.card = 2^m ∧ Apart L S ∧ ∀ x ∈ S,
        x ≡ 2^s*b+a [MOD 2^s*3^n] ∧ ∀ i ≤ L, Clock (x+i) t d := by
  let k := D-(s+oddSteps s a+3+7*m)
  have v : period (oddSteps s a+n) ≤ k := by unfold k; omega
  exact ⟨s+k+6*m+2,_,by unfold k; omega,rfl,interval_clocks l r v b m⟩

theorem many_clocks (L m D : ℕ)
    (g : 2*Fusion.depth 0 L+3+period (Fusion.depth 0 L)+7*m ≤ D) :
    ∃ t d, D = t+d ∧ ∃ S : Finset ℕ, S.card = 2^m ∧ Apart L S ∧
      ∀ x ∈ S, ∀ i ≤ L, Clock (x+i) t d := by
  obtain ⟨a,l,_,r⟩ := Fusion.pattern (by decide : 0 < 2^0) L
  have e := oddSteps_le (Fusion.depth 0 L) a
  have u : period (oddSteps (Fusion.depth 0 L) a+0) ≤ period (Fusion.depth 0 L) :=
    Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) e)
  obtain ⟨t,d,h,_,S,c,w,f⟩ := common_clocks l r (n := 0) (m := m)
    (show _ ≤ D by omega) 0
  exact ⟨t,d,h,S,c,w,fun _ hx => (f _ hx).2⟩

theorem lift_layer (l : a < 2^s) (r : Fusion.Run s a L)
    (v : period (oddSteps s a+n) ≤ k) (b D : ℕ) :
    ∃ S : Finset ℕ, (layer D).card ≤ S.card ∧ Apart L S ∧ ∀ x ∈ S,
      x ≡ 2^s*b+a [MOD 2^s*3^n] ∧
        ∀ i ≤ L, x+i ∈ layer (D+9+(s+k+(oddSteps s a+1))) := by
  obtain ⟨S,c,w,f⟩ := lift_targets l r v b (primeLayer (D+9))
    (fun _ h => (mem_prime.mp h).2)
  refine ⟨S,(unit_cover D).trans_eq c.symm,w,fun x hx => ?_⟩
  obtain ⟨e,z,hz,t⟩ := f x hx
  have q : z ∈ layer (D+7+2) := (mem_prime.mp hz).1
  exact ⟨e,fun i hi => layer_prepend q (t i hi)⟩

def lag (L : ℕ) := 10+2*Fusion.depth 0 L+period (Fusion.depth 0 L)

theorem layer_intervals (L D : ℕ) :
    ∃ S : Finset ℕ, (layer D).card ≤ S.card ∧ Apart L S ∧
      ∀ x ∈ S, ∀ i ≤ L, x+i ∈ layer (D+lag L) := by
  obtain ⟨a,l,_,r⟩ := Fusion.pattern (by decide : 0 < 2^0) L
  let s := Fusion.depth 0 L
  have e : oddSteps s a ≤ s := oddSteps_le _ _
  let k := period s + (s-oddSteps s a)
  have u : period (oddSteps s a+0) ≤ k :=
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide : 0 < 3) e)).trans
      (Nat.le_add_right _ _)
  obtain ⟨S,c,w,f⟩ := lift_layer l r u 0 D
  have q : D+9+(s+k+(oddSteps s a+1)) = D+lag L := by
    change _ = D+(10+2*s+period s)
    unfold k
    omega
  rw [← q]
  exact ⟨S,c,w,fun _ hx => (f _ hx).2⟩

theorem interval_fraction (L D : ℕ) (h : lag L ≤ D) :
    ∃ S : Finset ℕ, (layer D).card ≤ 2^lag L * S.card ∧ Apart L S ∧
      ∀ x ∈ S, ∀ i ≤ L, x+i ∈ layer D := by
  obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le h
  rw [e,add_comm (lag L)]
  obtain ⟨S,c,w,f⟩ := layer_intervals L j
  exact ⟨S,(layer_upper _ _).trans (Nat.mul_le_mul_left _ c),w,f⟩

end
end ConjectureLab.Collatz.Census
