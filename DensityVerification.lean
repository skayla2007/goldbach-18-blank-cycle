import RangeVerification
import GoldbachDensity

/-! Combine the upper and lower time bounds using ordinary even numbers
    and the first visit to either of the two threshold coordinates. -/
namespace GoldbachBounce.Density
open Clock

private theorem first_of_scanned {x : Int} {t : Nat} (h : Scanned t x) :
    ∃ u < t, FirstAt x u := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    obtain ⟨u,lt,m,path,atx⟩ := h
    by_cases earlier : Scanned u x
    · obtain ⟨v,vu,first⟩ := ih u lt earlier
      exact ⟨v, Nat.lt_trans vu lt, first⟩
    exact ⟨u, lt, earlier, m, path, atx⟩

-- For sufficiently large even n the first visit falls strictly between
-- the two deadlines exactly when the entire interval through n passes.
theorem first_window (c : Nat) :
    ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n → n % 2 = 0 →
      ∀ x : Int, (n : Int)+4 ≤ x → x ≤ (n : Int)+5 →
        (AllThrough n ↔ ∃ t, c*n^4 < t ∧ t < deadline n ∧ FirstAt x t) := by
  obtain ⟨k₀,late⟩ := superquartic c
  refine ⟨2*k₀+4, ?_⟩
  intro n hn even x lo hi
  let k := (n-4)/2
  have eq : 2*k+4=n := by unfold k; omega
  have reach := threshold_even n (by omega) even x lo hi
  constructor
  · intro good
    have ok := (threshold k x (by omega) (by omega)).mp (reach.mpr good)
    have scanned := (finite_threshold k x (by omega) (by omega)).mpr ok
    rw [eq] at scanned
    obtain ⟨t,early,first⟩ := first_of_scanned scanned
    obtain ⟨m,path,atx⟩ := first.2
    have lower := late k (by omega) t m path ⟨by omega, by omega⟩
    rw [eq] at lower
    exact ⟨t,lower,early,first⟩
  · rintro ⟨t,_,_,first⟩
    exact reach.mp ⟨t,first.2⟩

#print axioms first_window
#print axioms no_quartic
end GoldbachBounce.Density
