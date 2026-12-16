module

public import ConjectureLab.CollatzDigitWindows
public import ConjectureLab.CollatzArrivalBounds

/-!
# First-arrival labels and finite-state prediction
-/

@[expose] public section
namespace ConjectureLab.Collatz.Digit
open Fusion Partners
noncomputable section

variable {σ τ : Type*} {s : ℕ → σ} {c : σ}
variable {m K x y z b t d i j r u : ℕ}

private theorem travel (i j x : ℕ) :
    orbit step (i+j) x = orbit step j (orbit step i x) := by
  induction i generalizing x with
  | zero => simp [orbit]
  | succ i ih => rw [Nat.succ_add,orbit,orbit,ih]

theorem append_first (h : First t d y z) (p : First i j z 1) (l : 0 < z) :
    First (t+i) (d+j) y 1 := by
  refine ⟨h.1.join p.1,?_,?_⟩
  · rw [show t+i+(d+j)=t+d+(i+j) by omega,travel,h.2.1,p.2.1]
  intro k hk
  by_cases a : k < t+d
  · exact lt_of_le_of_lt l (h.2.2 _ a)
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt a)
  rw [travel,h.2.1]
  exact p.2.2 e (by omega)

theorem first_of_reaches (l : 0 < z) (p : ReachesOne step z) :
    ∃ i j, First i j z 1 := by
  have pos (n x : ℕ) (a : 0 < x) : 0 < orbit shortcut n x := by
    induction n generalizing x with
    | zero => exact a
    | succ n ih => exact ih _ (by unfold shortcut; split <;> omega : 0 < shortcut x)
  have q := (reachesOne_iff_shortcut z).mp p
  let i := Nat.find q
  have g : orbit shortcut i z = 1 := Nat.find_spec q
  refine ⟨i,oddSteps i z,⟨g,rfl⟩,by rw [Periods.expand,g],expand_above ?_⟩
  intro n hn
  have e : orbit shortcut n z ≠ 1 := Nat.find_min q hn
  have := pos n z l
  omega

theorem first_unique (h : First t d y z) (p : First i j y z) : t = i ∧ d = j := by
  have a : t+d = i+j := by
    rcases lt_trichotomy (t+d) (i+j) with l | e | l
    · exact ((p.2.2 _ l).ne h.2.1.symm).elim
    · exact e
    exact ((h.2.2 _ l).ne p.2.1.symm).elim
  have b := h.1.2
  have g := p.1.2
  rcases le_total t i with l | l
  · have := oddSteps_mono l y
    omega
  have := oddSteps_mono l y
  omega

/-- A joint label of the first visit to one, with no convention at
nonterminating inputs. -/
def Label (m r u y : ℕ) : Prop :=
  ∃ t d, First t d y 1 ∧ t%m = r ∧ d%m = u

theorem Label.reaches (p : Label m r u y) : ReachesOne step y := by
  obtain ⟨t,d,h,_⟩ := p
  exact ⟨t+d,h.2.1⟩

theorem Label.unique {a e : ℕ} (p : Label m r u y) (q : Label m a e y) :
    r = a ∧ u = e := by
  obtain ⟨t,d,h,rfl,rfl⟩ := p
  obtain ⟨i,j,g,rfl,rfl⟩ := q
  obtain ⟨rfl,rfl⟩ := first_unique h g
  exact ⟨rfl,rfl⟩

private theorem correct (hr : r < m) (j : ℕ) :
    ∃ a < m, ∀ i : ℕ, i%m = a → (i+j)%m = r := by
  have e := Nat.mod_lt j (show 0 < m by omega)
  refine ⟨(r+m-j%m)%m,Nat.mod_lt _ (by omega),fun i hi => ?_⟩
  rw [Nat.add_mod,hi,Nat.mod_add_mod,Nat.sub_add_cancel (by omega),Nat.add_mod_right,
    Nat.mod_eq_of_lt hr]

/-- Transfer every convergent target prime to three into a specified
state and label, with a bounded number of extra ordinary steps. -/
theorem Universal.transfer (p : Universal s c m K) (hz : ¬3 ∣ z) (h : ReachesOne step z)
    (hr : r < m) (hu : u < m) :
    ∃ y, z < y ∧ y ≤ K*z ∧ s y = c ∧ Label m r u y ∧
      ∃ i ≤ K, orbit step i y = z := by
  have l : 0 < z := by omega
  obtain ⟨i,j,q⟩ := first_of_reaches l h
  obtain ⟨a,ha,f⟩ := correct hr i
  obtain ⟨e,he,g⟩ := correct hu j
  obtain ⟨y,t,d,b,o,w,_,k,h₁,h₂,v⟩ := p z hz a ha e he
  exact ⟨y,o,w,b,⟨t+i,d+j,append_first v q l,f _ h₁,g _ h₂⟩,t+d,k,v.2.1⟩

/-- No state readout can predict a nonconstant function of the two
residues, even on the promise that the input reaches one. -/
theorem Reader.no_prediction [Finite σ] (p : Reader b s) (hb : 1 < b)
    (out : σ → τ) (g : ℕ → ℕ → τ)
    {a e : ℕ} (hr : r < m) (hu : u < m) (ha : a < m) (he : e < m)
    (ne : g r u ≠ g a e) :
    ∃ y t d, 0 < y ∧ First t d y 1 ∧ out (s y) ≠ g (t%m) (d%m) := by
  obtain ⟨c,f⟩ := p.universal hb
  obtain ⟨_,_,v⟩ := f m (by omega)
  have h : ¬3 ∣ 1 := by decide
  obtain ⟨y,t,d,o,l,_,_,_,x,z,q⟩ := v 1 h r hr u hu
  by_cases j : out c = g r u
  · obtain ⟨y',t',d',o',l',_,_,_,x',z',q'⟩ := v 1 h a ha e he
    exact ⟨_,_,_,by omega,q',by rwa [o',j,x',z']⟩
  exact ⟨_,_,_,by omega,q,by rwa [o,x,z]⟩

end
end ConjectureLab.Collatz.Digit
