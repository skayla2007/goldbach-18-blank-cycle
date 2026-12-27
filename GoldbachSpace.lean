import GoldbachClock
/- How the finite lists used in the clock proof record the extreme
   coordinates actually scanned by the head. -/
namespace GoldbachBounce.Clock
open State

namespace Guarded

def width (x : Config) := x.left.length + x.right.length

-- Each successful transition stores exactly the cells already represented
-- together with the one just scanned. No erasure shrinks this interval.
theorem update (x y : Config) (e : step x = some y) :
    width y = max (width x) (x.left.length+1) := by
  unfold step at e
  split at e
  · contradiction
  split at e
  · contradiction
  cases h : IntegerTape.rule x.state (x.right.headD false) with
  | none => rw [h] at e; contradiction
  | some a =>
    rw [h] at e
    rcases x with ⟨s,l,r⟩
    rcases a with ⟨w,d,u⟩
    cases d <;> cases l <;> simp [IntegerTape.shift] at e
    all_goals subst y; simp [width]; omega

theorem split {x z : Config} {n i : Nat}
    (g : run x n = some z) (le : i ≤ n) :
    ∃ y, run x i = some y ∧ run y (n-i) = some z := by
  rw [← Nat.add_sub_of_le le,run_add] at g
  cases h : run x i with
  | none => rw [h] at g; contradiction
  | some y =>
    rw [h] at g
    exact ⟨y,rfl,g⟩

theorem history {x z : Config} {n : Nat} (e : run x n = some z) (i : Nat) :
    i < width z ↔ i < width x ∨ ∃ t < n, ∃ y, run x t = some y ∧ i ≤ y.left.length := by
  induction n generalizing x with
  | zero =>
    change some x = some z at e
    cases Option.some.inj e
    simp
  | succ n ih =>
    rw [run] at e
    cases h : step x with
    | none => rw [h] at e; contradiction
    | some a =>
      rw [h] at e
      change run a n = some z at e
      rw [ih e,update _ _ h]
      constructor
      · rintro (small | ⟨t,lt,y,g,le⟩)
        · by_cases w : i < width x
          · exact .inl w
          exact .inr ⟨0,by omega,x,rfl,by omega⟩
        · refine .inr ⟨t+1,by omega,y,?_,le⟩
          rw [run,h]
          exact g
      · rintro (small | ⟨t,lt,y,g,le⟩)
        · exact .inl (by omega)
        · cases t with
          | zero =>
            change some x = some y at g
            cases Option.some.inj g
            exact .inl (by omega)
          | succ t =>
            rw [run,h] at g
            exact .inr ⟨t,by omega,y,g,le⟩

theorem new_cells {x z : Config} {n : Nat} (e : run x n = some z)
    (i : Nat) (lo : width x ≤ i) (hi : i < width z) :
    ∃ t < n, ∃ y, run x t = some y ∧ i = y.left.length := by
  induction n generalizing x with
  | zero =>
    change some x = some z at e
    cases Option.some.inj e
    omega
  | succ n ih =>
    rw [run] at e
    cases h : step x with
    | none => rw [h] at e; contradiction
    | some a =>
      rw [h] at e
      change run a n = some z at e
      by_cases early : i < width a
      · have add := update _ _ h
        have : x.left.length ≤ width x := Nat.le_add_right _ _
        exact ⟨0,by omega,x,rfl,by omega⟩
      obtain ⟨t,lt,y,g,eq⟩ := ih e (Nat.le_of_not_lt early)
      refine ⟨t+1,by omega,y,?_,eq⟩
      rw [run,h]
      exact g

end Guarded

def Scanned (t : Nat) (j : Int) :=
  ∃ u < t, ∃ m, IntegerTape.run IntegerTape.seed u = some m ∧ m.head = j

theorem past (i : Nat) : 30 ≤ (checkpoint i).time := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    rw [checkpoint,jump]
    split
    · exact ih
    · dsimp only
      split <;> dsimp only <;> omega

theorem initial_neg (i : Nat) (j : Int) (lo : -2 ≤ j) (hi : j < 0) :
    Scanned (checkpoint i).time j := by
  have t := past i
  rw [Scanned,start_eq]
  have s : j = -2 ∨ j = -1 := by omega
  rcases s with rfl | rfl
  · refine ⟨18,by omega,?_⟩
    rw [IntegerTape.run_embed]
    exact ⟨_,rfl,rfl⟩
  · refine ⟨1,by omega,?_⟩
    rw [IntegerTape.run_embed]
    exact ⟨_,rfl,rfl⟩

theorem footprint (i : Nat) (j : Int) :
    Scanned (checkpoint i).time j ↔
      -2 ≤ j ∧ j ≤ (checkpoint i).p + (checkpoint i).q + (3 : Int) := by
  have e := (valid i).2.2.2
  have w : Guarded.width (pair (checkpoint i).p (checkpoint i).q) =
      (checkpoint i).p + (checkpoint i).q + 6 := by simp [Guarded.width,pair,ones]; omega
  constructor
  · rintro ⟨u,lt,m,g,rfl⟩
    obtain ⟨y,f,_⟩ := Guarded.split e (Nat.le_of_lt lt)
    rw [start_eq,Guarded.physical f] at g
    cases Option.some.inj g
    have a := (Guarded.history e y.left.length).mpr (.inr ⟨u,lt,y,f,Nat.le_refl _⟩)
    change -2 ≤ Guarded.pos y ∧ Guarded.pos y ≤ _
    unfold Guarded.pos
    omega
  · rintro ⟨lo,hi⟩
    by_cases neg : j < 0
    · exact initial_neg i j lo neg
    obtain ⟨u,lt,y,g,eq⟩ := Guarded.new_cells e (j.toNat+2) (by
      change 2 ≤ j.toNat+2
      omega) (by omega)
    refine ⟨u,lt,IntegerTape.embed (Guarded.pos y) y,?_,?_⟩
    · rw [start_eq,Guarded.physical g]
    · change Guarded.pos y = j
      unfold Guarded.pos
      omega

end GoldbachBounce.Clock
