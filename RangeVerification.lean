import Verification
import GoldbachFirst

/-! State the coordinate tests directly for an even number n.
The equivalence for the complete range also works without assuming n is even. -/
namespace GoldbachBounce.Clock
open IntegerTape (LeastFailure)

def AllThrough (n : Nat) : Prop :=
  ∀ j : Nat, 4 ≤ j → j % 2 = 0 → j ≤ n → HasPair j

def ExactRange (n : Nat) : Prop :=
  ∀ j : Int, Reached j ↔ -2 ≤ j ∧ j ≤ (n : Int)+3

theorem threshold_even (n : Nat) (ge : 4 ≤ n) (even : n % 2 = 0)
    (x : Int) (lo : (n : Int)+4 ≤ x) (hi : x ≤ (n : Int)+5) :
    Reached x ↔ AllThrough n := by
  let k := (n-4)/2
  have e : 2*k+4 = n := by unfold k; omega
  rw [threshold k x (by omega) (by omega)]
  constructor
  · intro h j g v le
    have a := h ((j-4)/2) (by omega)
    rwa [show 2*((j-4)/2)+4 = j by omega] at a
  · intro h i le
    exact h _ (by omega) (by omega) (by omega)

theorem range_of_least {n : Nat} (h : LeastFailure n) : ExactRange n := by
  obtain ⟨ge,even,bad,prior⟩ := h
  let k := (n-4)/2
  have eq : 2*k+4=n := by unfold k; omega
  rcases stages k with ⟨good,_⟩ | ⟨i,le,_,no,atp⟩
  · have ok := good k (Nat.le_refl _)
    rw [eq] at ok
    exact (bad ok).elim
  · have same : 2*i+4=n := by
      apply Classical.byContradiction
      intro hn
      exact no (prior _ (by omega) (by omega) (by omega))
    intro j
    rw [failed_range _ atp]
    omega

theorem range_iff (n : Nat) : ExactRange n ↔ LeastFailure n := by
  refine ⟨?_,range_of_least⟩
  intro h
  have no : ¬ Goldbach := by
    intro good
    have u := right_unbounded.mpr good ((n : Int)+4) (by omega)
    have r := (h _).mp u
    omega
  obtain ⟨k,bad⟩ := IntegerTape.counterexample_iff.mpr (IntegerTape.event_iff.mpr no)
  obtain ⟨m,g⟩ := IntegerTape.least_exists (by omega) (by omega) bad
  have b := range_of_least g
  have u := (b _).mp ((h ((n : Int)+3)).mpr (by omega))
  have v := (h _).mp ((b ((m : Int)+3)).mpr (by omega))
  rwa [show n=m by omega]

-- The first pair for 14 follows 7+5. Compute only eleven jumps here.
theorem example12 :
    FirstAt 16 2508 ∧ FirstAt 17 2509 ∧
    IntegerTape.run IntegerTape.seed 2560 = some (IntegerTape.embed 0 (pair 12 2)) := by
  have x : checkpoint 10 = ⟨2062,7,5⟩ := by decide +kernel
  have y : checkpoint 11 = ⟨2560,12,2⟩ := by decide +kernel
  have p : IsPrime 7 := (prime 7 _ (correct 7 (by decide))).mpr (by decide +kernel)
  have q : IsPrime 5 := (prime 5 _ (correct 5 (by decide))).mpr (by decide +kernel)
  have g := first_two 10 7 5 (by rw [x]) (by rw [x]) p q
  rw [x] at g
  have h := anchored 11
  rw [y] at h
  exact ⟨g.1,g.2,h⟩

#print axioms example12
#print axioms first_two
#print axioms anchored
#print axioms footprint
#print axioms threshold_even
#print axioms range_iff
#print axioms right_unbounded

end GoldbachBounce.Clock
