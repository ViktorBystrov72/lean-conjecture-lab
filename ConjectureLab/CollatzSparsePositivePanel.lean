module

public import ConjectureLab.CollatzSparsePositiveBudget

/-!
# Exact prefix answers using the reduced odd-step cap

The budget applies both to the panel with a tie rule and to the
panel for a promised odd start. The separation hypotheses concern
the smaller family of possible prefix odd counts.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive

noncomputable section

variable {I : Finset ℕ} {R H : ℕ → ℕ}
  {n k j W x t d s a D : ℕ}

theorem panel (input : IntervalInput)
    (p : PrefixRuns.Panel I R H (2^j*W) (2^j*(W+1)) (cap n k) k)
    (cnt : I.card=2*k) (pos : 0 < k) (high : ∀ i ∈ I, H i ≤ 2*W)
    (lo : 2^j*W ≤ x) (hi : x < 2^j*(W+1)) (size : x < 2^n)
    (c : Delays.Clock x t d) (few : PrefixRuns.count t x ≤ k) :
    PrefixRuns.Answer I R H (cap n k) k W j s a ↔ s=t ∧ a=d := by
  have bd := promised_cap input c size few
  obtain ⟨u,y,ys,v,rfl,rfl,h,le⟩ := PrefixRuns.count_iff.mp ⟨c,few⟩
  exact p.decode cnt pos high h le lo hi bd

theorem panel_odd (input : IntervalInput)
    (p : PrefixRuns.Panel I R H (2^j*W) (2^j*(W+1)) (cap n k) k)
    (cnt : I.card+1=2*k) (high : ∀ i ∈ I, H i ≤ 2^j*W)
    (lo : 2^j*W ≤ x) (hi : x < 2^j*(W+1)) (size : x < 2^n)
    (c : Delays.Clock x t d) (few : PrefixRuns.count t x ≤ k) (o : x%2=1) :
    k ≤ PrefixRuns.votes I R H (2^j*W) (2^j*(W+1)) (cap n k) k s a ↔
      s=t ∧ a=d := by
  have bd := promised_cap input c size few
  obtain ⟨ys,h⟩ := PrefixRuns.odd_chain c o
  rw [h.count_eq] at few
  exact p.odd cnt high h few lo hi.le bd

def Promised (x k : ℕ) := ∃ t d, Delays.Clock x t d ∧ PrefixRuns.count t x ≤ k

theorem exact_time (input : IntervalInput)
    (p : PrefixRuns.Panel I R H (2^j*W) (2^j*(W+1)) (cap n k) k)
    (cnt : I.card=2*k) (pos : 0 < k) (high : ∀ i ∈ I, H i ≤ 2*W)
    (lo : 2^j*W ≤ x) (hi : x < 2^j*(W+1)) (size : x < 2^n)
    (promise : Promised x k) :
    (∃ s a, PrefixRuns.Answer I R H (cap n k) k W j s a ∧ D=s+a) ↔
      Delays.Arrival x D := by
  obtain ⟨t,d,c,few⟩ := promise
  constructor
  · rintro ⟨s,a,h,rfl⟩
    obtain ⟨rfl,rfl⟩ := (panel input p cnt pos high lo hi size c few).mp h
    exact c.first.2
  intro arrival
  obtain ⟨s,a,h,rfl⟩ := (Delays.first_iff c.pos).mp arrival
  exact ⟨s,a,(panel input p cnt pos high lo hi size c few).mpr (h.unique c),rfl⟩

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive
