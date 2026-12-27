import GoldbachSpace
/- A finite threshold for each initial segment of Goldbach.
   Reaching one absolute coordinate suffices. -/
namespace GoldbachBounce.Clock
open State

def Reached (j : Int) :=
  ∃ t m, IntegerTape.run IntegerTape.seed t = some m ∧ m.head = j

def CorrectThrough (k : Nat) := ∀ i ≤ k, HasPair (2*i+4)

def AtPair (p q : Nat) :=
  ∃ i, (checkpoint i).p = p ∧ (checkpoint i).q = q

theorem follows (p q : Nat) (hp : 2 ≤ p) (hq : 2 ≤ q) (atp : AtPair p q) :
    (IsPrime p ∧ IsPrime q ∧ AtPair (p+q) 2) ∨
    (¬ (IsPrime p ∧ IsPrime q) ∧ AtPair (p-1) (q+1)) := by
  obtain ⟨i,h,g⟩ := atp
  have a := prime p _ (correct p hp)
  have b := prime q _ (correct q hq)
  have lt : ¬ p < 2 := by omega
  by_cases ok : factor p = 1 ∧ factor q = 1
  · exact .inl ⟨a.mpr ok.1,b.mpr ok.2,i+1,by simp [checkpoint,jump,h,g,lt,ite_eq_left ok],
      by simp [checkpoint,jump,h,g,lt,ite_eq_left ok]⟩
  exact .inr ⟨fun y => ok ⟨a.mp y.1,b.mp y.2⟩,i+1,
    by simp [checkpoint,jump,h,g,lt,ite_eq_right ok],by simp [checkpoint,jump,h,g,lt,ite_eq_right ok]⟩

theorem visit_stage (p q : Nat) (hp : 1 ≤ p) (hq : 2 ≤ q) (atp : AtPair p q) :
    (Available p q ∧ AtPair (p+q) 2) ∨ (¬Available p q ∧ AtPair 1 (p+q-1)) := by
  induction p generalizing q with
  | zero => omega
  | succ p ih =>
    by_cases last : p = 0
    · subst p
      refine .inr ⟨?_, by rw [show 0+1+q-1=q by omega]; exact atp⟩
      rintro ⟨a,b,⟨ha,_⟩,_,_,le⟩
      omega
    rcases follows (p+1) q (by omega) hq atp with ⟨l,r,g⟩ | ⟨no,g⟩
    · exact .inl ⟨⟨_,_,l,r,rfl,Nat.le_refl _⟩,g⟩
    rcases ih (q+1) (by omega) (by omega) g with ⟨⟨a,b,u,v,sz,le⟩,hit⟩ | ⟨na,hit⟩
    · rw [show p+(q+1) = p+1+q by omega] at hit
      exact .inl ⟨⟨a,b,u,v,by omega,by omega⟩,hit⟩
    rw [show p+(q+1) = p+1+q by omega] at hit
    refine .inr ⟨?_,hit⟩
    rintro ⟨a,b,u,v,sz,le⟩
    have diff : a ≠ p+1 := by
      intro ha
      have hb : b = q := by omega
      exact no ⟨ha ▸ u,hb ▸ v⟩
    exact na ⟨a,b,u,v,by omega,by omega⟩

theorem stages (k : Nat) :
    (CorrectThrough k ∧ AtPair (2*k+4) 2) ∨
    ∃ i ≤ k, (∀ j < i, HasPair (2*j+4)) ∧ ¬ HasPair (2*i+4) ∧ AtPair 1 (2*i+3) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have prev : ((∀ j < k, HasPair (2*j+4)) ∧ AtPair (2*k+2) 2) ∨
        ∃ i ≤ k, (∀ j < i, HasPair (2*j+4)) ∧ ¬ HasPair (2*i+4) ∧ AtPair 1 (2*i+3) := by
      cases k with
      | zero => exact .inl ⟨fun _ lt => by omega,0,rfl,rfl⟩
      | succ k =>
        rcases ih k (by omega) with ⟨good,r⟩ | ⟨i,le,h⟩
        · rw [show 2*(k+1)+2=2*k+4 by omega]
          exact .inl ⟨fun j lt => good j (by omega),r⟩
        exact .inr ⟨i,by omega,h⟩
    rcases prev with ⟨good,r⟩ | b
    · rcases visit_stage (2*k+2) 2 (by omega) (by omega) r with
        ⟨⟨a,b,l,m,v,_⟩,nx⟩ | ⟨no,hit⟩
      · refine .inl ⟨?_,nx⟩
        intro j le
        by_cases eq : j = k
        · exact ⟨a,b,l,m,by omega⟩
        exact good j (by omega)
      refine .inr ⟨k,Nat.le_refl _,good,?_,hit⟩
      rintro ⟨a,b,l,m,v⟩
      have := m.1
      exact no ⟨a,b,l,m,v,by omega⟩
    exact .inr b

-- At the p=1 checkpoint the remainder of the run never leaves 0..2.
theorem tail_bound (q t : Nat) (m : IntegerTape.Machine)
    (e : IntegerTape.run (IntegerTape.embed 0 (pair 1 q)) t = some m) :
    0 ≤ m.head ∧ m.head ≤ 2 := by
  have after : ∀ (n : Nat) (u : IntegerTape.Machine),
      IntegerTape.run (IntegerTape.embed 2 (trap q)) n = some u →
      1 ≤ u.head ∧ u.head ≤ 2 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro u g
      match n with
      | 0 =>
        cases Option.some.inj g
        change 1 ≤ (2 : Int) ∧ (2 : Int) ≤ 2
        decide
      | 1 =>
        rw [IntegerTape.run_embed] at g
        cases Option.some.inj g
        change 1 ≤ (1 : Int) ∧ (1 : Int) ≤ 2
        decide
      | k+2 =>
        rw [Nat.add_comm, IntegerTape.run_add, IntegerTape.twoSteps] at g
        exact ih k (by omega) u g
  match t with
  | 0 =>
    cases Option.some.inj e
    change 0 ≤ (0 : Int) ∧ (0 : Int) ≤ 2
    decide
  | 1 =>
    rw [IntegerTape.run_embed] at e
    cases Option.some.inj e
    change 0 ≤ (1 : Int) ∧ (1 : Int) ≤ 2
    decide
  | n+2 =>
    rw [Nat.add_comm,IntegerTape.run_add,IntegerTape.run_embed] at e
    have g := after n m e
    omega

theorem failed_range (q : Nat) (r : AtPair 1 q) (j : Int) :
    Reached j ↔ -2 ≤ j ∧ j ≤ (q : Int)+4 := by
  obtain ⟨i,h,g⟩ := r
  have u := footprint i j
  rw [h,g] at u
  constructor
  · rintro ⟨t,m,e,rfl⟩
    by_cases lt : t < (checkpoint i).time
    · have := u.mp ⟨t,lt,m,e,rfl⟩
      omega
    have f := anchored i
    rw [h,g] at f
    rw [← Nat.add_sub_of_le (Nat.le_of_not_lt lt),IntegerTape.run_add,f] at e
    have := tail_bound q _ m e
    omega
  · intro w
    obtain ⟨t,_,m,e,y⟩ := u.mpr (by omega)
    exact ⟨t,m,e,y⟩

-- For n = 2*k+4, the old frontier was n+3. The next two cells
-- are read exactly when the entire initial segment is successful.
theorem threshold (k : Nat) (j : Int)
    (lo : 2*(k : Int)+8 ≤ j) (hi : j ≤ 2*(k : Int)+9) :
    Reached j ↔ CorrectThrough k := by
  rcases stages k with ⟨ok,i,h,g⟩ | ⟨i,le,_,bad,r⟩
  · obtain ⟨t,_,m,e,y⟩ := (footprint i j).mpr (by omega)
    exact ⟨fun _ => ok,fun _ => ⟨t,m,e,y⟩⟩
  · exact ⟨fun h => by have := (failed_range _ r j).mp h; omega,fun h => (bad (h i le)).elim⟩

theorem right_unbounded : (∀ j : Int, 0 ≤ j → Reached j) ↔ Goldbach := by
  constructor
  · intro all k
    exact ((threshold k _ (Int.le_refl _) (by omega)).mp (all _ (by omega))) k (by omega)
  · intro good j lo
    rcases stages j.toNat with ⟨_,i,h,g⟩ | ⟨k,_,_,bad,_⟩
    · obtain ⟨t,_,m,e,y⟩ := (footprint i j).mpr (by omega)
      exact ⟨t,m,e,y⟩
    · exact (bad (good k)).elim

end GoldbachBounce.Clock
