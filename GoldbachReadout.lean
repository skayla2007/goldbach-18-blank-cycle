import GoldbachBounds
/- A bounded-time readout. At a specified even instant, inspecting the
   state and three fixed cells suffices to test a finite prefix. -/
namespace GoldbachBounce.Clock
open State
open IntegerTape (Machine)

theorem parity (m v : Machine) (n : Nat) (e : IntegerTape.run m n = some v) :
    (m.head + n) % 2 = v.head % 2 := by
  induction n generalizing m with
  | zero =>
    cases Option.some.inj e
    simp
  | succ n ih =>
    rw [IntegerTape.run,IntegerTape.step] at e
    cases h : IntegerTape.rule m.state (m.cell m.head) with
    | none => rw [h] at e; contradiction
    | some a =>
      rw [h] at e
      have f := ih (IntegerTape.perform m a) e
      change (IntegerTape.move a m.head + (n : Int)) % 2 = v.head % 2 at f
      unfold IntegerTape.move at f
      split at f <;> omega

theorem checkpoint_even (i : Nat) : (checkpoint i).time%2=0 := by
  have h := parity _ _ _ (anchored i)
  change ((0 : Int) + ↑(checkpoint i).time)%2 = 0%2 at h
  omega

def Flag (m : Machine) : Prop :=
  m.state = B ∧ m.head=2 ∧ m.cell 1 = true ∧ m.cell 2 = false

theorem keep {t : Nat} {m : Machine}
    (path : IntegerTape.run IntegerTape.seed t = some m) (f : Flag m) (d : Nat) :
    IntegerTape.run IntegerTape.seed (t+2*d) = some m := by
  obtain ⟨s,h,l,r⟩ := f
  have cycle := IntegerTape.localBounce m s (by rwa [h]) (by rwa [h])
  induction d with
  | zero => exact path
  | succ d ih =>
    rw [show t+2*(d+1)=t+2*d+2 by omega,IntegerTape.run_add,ih]
    exact cycle

theorem past_flag {t u : Nat} {m : Machine}
    (path : IntegerTape.run IntegerTape.seed t = some m) (f : Flag m)
    (le : t ≤ u) (even : u%2=0) :
    IntegerTape.run IntegerTape.seed u = some m := by
  have e := parity _ _ _ path
  change ((0 : Int)+t)%2 = m.head%2 at e
  rw [f.2.1] at e
  rw [show u=t+2*((u-t)/2) by omega]
  exact keep path f _

theorem flags_equal {t u : Nat} {m v : Machine}
    (a : IntegerTape.run IntegerTape.seed t = some m) (b : Flag m)
    (c : IntegerTape.run IntegerTape.seed u = some v) (d : Flag v) : m=v := by
  have x := past_flag (u:=2*(t+u)) a b (by omega) (by omega)
  have y := past_flag (u:=2*(t+u)) c d (by omega) (by omega)
  exact Option.some.inj (x.symm.trans y)

theorem trap_bit (q i : Nat) : (IntegerTape.embed 2 (trap q)).cell (i+3) = true ↔ i < q+1 := by
  have count (n j : Nat) : IntegerTape.read (ones n [false]) j = true ↔ j < n := by
    induction n generalizing j with
    | zero => cases j <;> simp [ones,IntegerTape.read]
    | succ n ih =>
      rw [one]
      cases j with
      | zero => simp [IntegerTape.read]
      | succ j => exact (ih j).trans (Nat.succ_lt_succ_iff.symm)
  change IntegerTape.symbol _ _ ((i : Int)+3-2) = true ↔ _
  rw [show (i : Int)+3-2=((i+1 : Nat) : Int) by omega]
  exact count _ _

theorem trap_flag (q : Nat) : Flag (IntegerTape.embed 2 (trap q)) :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem flagged {t : Nat} {m : Machine} (path : IntegerTape.run IntegerTape.seed t = some m)
    (f : Flag m) :
    ∃ k, (∀ j<k, HasPair (2*j+4)) ∧ ¬ HasPair (2*k+4) ∧
      m = IntegerTape.embed 2 (trap (2*k+3)) := by
  obtain ⟨j,bad⟩ := IntegerTape.counterexample_iff.mpr
    ⟨t,m,path,f.1,by rw [f.2.1]; exact f.2.2.2,by rw [f.2.1]; exact f.2.2.1⟩
  rcases stages j with ⟨ok,_⟩ | ⟨k,_,good,no,i,a,b⟩
  · exact (bad (ok _ (Nat.le_refl _))).elim
  have e := anchored_signal _ a
  rw [b] at e
  exact ⟨k,good,no,flags_equal path f e (trap_flag _)⟩

-- At this even time, detect the cycle *and* check that it did not start
-- on an input past the bound. The word to the right begins at cell 3.
def Reject (n : Nat) (m : Machine) := Flag m ∧ m.cell (n+3) = false

theorem single_readout (k t : Nat) (m : Machine) (le : deadline (2*k+4) ≤ t)
    (even : t%2 = 0) (path : IntegerTape.run IntegerTape.seed t = some m) :
    Reject (2*k+4) m ↔ ¬ CorrectThrough k := by
  constructor
  · rintro ⟨f,c⟩ good
    obtain ⟨j,_,bad,eq⟩ := flagged path f
    have z := trap_bit (2*j+3) (2*k+4)
    rw [eq] at c
    have u : ¬ 2*k+4 < 2*j+3+1 := by
      intro lt
      have v := z.mpr lt
      rw [c] at v
      contradiction
    exact bad (good _ (by omega))
  intro no
  rcases stages k with ⟨g,_⟩ | ⟨j,h,good,bad,_⟩
  · exact (no g).elim
  obtain ⟨i,⟨a,b⟩,_,v⟩ := failure_signal j good bad
  have e := anchored_signal i a
  rw [b] at e
  have w := deadline_mono (show 2*j+4 ≤ 2*k+4 by omega)
  have r := past_flag e (trap_flag _) (by omega) even
  cases Option.some.inj (path.symm.trans r)
  refine ⟨trap_flag _,?_⟩
  have z := trap_bit (2*j+3) (2*k+4)
  have ne : ¬ (IntegerTape.embed 2 (trap (2*j+3))).cell ((↑(2*k+4) : Int)+3) = true :=
    fun hh => by have := z.mp hh; omega
  exact Bool.eq_false_iff.mpr ne


-- Strengthening the guard in GoldbachClock allows a location test that
-- does not look at any local cell. M never works at or left of 1 during
-- a completed checkpoint interval.
def Alarm (m : Machine) := m.state = M ∧ m.head ≤ 1

theorem safe_before {t i : Nat} {m : Machine}
    (path : IntegerTape.run IntegerTape.seed t = some m)
    (lt : t < (checkpoint i).time) : ¬ Alarm m := by
  obtain ⟨x,g,f⟩ := Guarded.split (valid i).2.2.2 (Nat.le_of_lt lt)
  rw [start_eq,Guarded.physical g] at path
  cases Option.some.inj path
  rintro ⟨s,j⟩
  change x.state=M at s
  change (x.left.length : Int)-2 ≤ 1 at j
  obtain ⟨k,h⟩ : ∃ k,(checkpoint i).time-t=k+1 := ⟨(checkpoint i).time-t-1,by omega⟩
  rw [h,Guarded.run,Guarded.step,ite_eq_left ⟨s,by omega⟩] at f
  contradiction

def sounding (q : Nat) : Machine :=
  IntegerTape.embed 1 ⟨M,[true,false,false], true::false::ones (q+1) [false]⟩

theorem move_once (q : Nat) :
    IntegerTape.run (IntegerTape.embed 2 (trap q)) 1 = some (sounding q) := by
  rw [IntegerTape.run_embed]
  rfl

theorem loud {t : Nat} {m : Machine} (path : IntegerTape.run IntegerTape.seed t = some m)
    (f : Alarm m) : ∃ j, (∀ k<j, HasPair (2*k+4)) ∧ ¬ HasPair (2*j+4) ∧
      m = sounding (2*j+3) := by
  rcases stages (6*t+1) with ⟨ok,_⟩ | ⟨j,_,prev,bad,_⟩
  · obtain ⟨i,_,h,_⟩ := stage_start (6*t+1) (fun a le => ok a (by omega))
    unfold floorTime clock at h
    exact (safe_before (i:=i) path (by omega) f).elim
  obtain ⟨i,⟨a,b⟩,_⟩ := failure_signal _ prev bad
  have lo : (checkpoint i).time ≤ t := Nat.le_of_not_lt (fun h => safe_before path h f)
  have par := checkpoint_even i
  have e := anchored i
  rw [a,b] at e
  by_cases h : t = (checkpoint i).time
  · rw [h,e] at path
    cases Option.some.inj path
    cases f.1
  by_cases h' : t = (checkpoint i).time+1
  · rw [h',IntegerTape.run_add,e] at path
    change IntegerTape.run (IntegerTape.embed 0 (pair 1 (2*j+3))) 1 = some m at path
    rw [IntegerTape.run_embed] at path
    cases Option.some.inj path
    cases f.1
  have u := anchored_signal i a
  rw [b] at u
  by_cases even : t%2 = 0
  · have l := past_flag u (trap_flag _) (u:=t) (by omega) even
    cases Option.some.inj (path.symm.trans l)
    cases f.1
  have l := past_flag u (trap_flag _) (u:=t-1) (by omega) (by omega)
  rw [show t=t-1+1 by omega,IntegerTape.run_add,l] at path
  exact ⟨j,prev,bad,Option.some.inj (path.symm.trans (move_once _))⟩

theorem sound_bit (q i : Nat) : (sounding q).cell (i+3) = true ↔ i < q+1 := by
  change IntegerTape.symbol _ _ ((i : Int)+3-1) = true ↔ _
  rw [show (i : Int)+3-1=((i+2 : Nat) : Int) by omega]
  have f := trap_bit q i
  change IntegerTape.symbol _ _ ((i : Int)+3-2) = true ↔ _ at f
  rw [show (i : Int)+3-2=((i+1 : Nat) : Int) by omega] at f
  exact f

theorem alarm_iff : (∃ t m, IntegerTape.run IntegerTape.seed t = some m ∧
    m.state=M ∧ m.head=1) ↔ ¬ Goldbach := by
  constructor
  · rintro ⟨t,m,h,b,c⟩ g
    obtain ⟨j,_,bad,_⟩ := loud h ⟨b,by omega⟩
    exact bad (g j)
  intro bad
  obtain ⟨k,b⟩ := IntegerTape.counterexample_iff.mpr (IntegerTape.event_iff.mpr bad)
  rcases stages k with ⟨ok,_⟩ | ⟨_,_,_,_,i,a,c⟩
  · exact (b (ok _ (by omega))).elim
  have z := anchored_signal i a
  exact ⟨(checkpoint i).time + 2 + 1,sounding _,by rw [IntegerTape.run_add,z]; exact move_once _,rfl,rfl⟩


-- One remote bit at any sufficiently late odd instant.
theorem one_bit (k t : Nat) (m : Machine)
    (le : deadline (2*k+4) < t) (odd : t%2=1)
    (path : IntegerTape.run IntegerTape.seed t = some m) :
    (m.state=M ∧ m.head=1 ∧ m.cell ((↑(2*k+4) : Int)+3) = false) ↔
      ¬ CorrectThrough k := by
  constructor
  · rintro ⟨s,h,c⟩ g
    obtain ⟨j,_,bad,eq⟩ := loud path ⟨s,by omega⟩
    by_cases jle : j ≤ k
    · exact bad (g j jle)
    have z := (sound_bit (2*j+3) (2*k+4)).mpr (by omega)
    rw [eq,z] at c
    contradiction
  intro no
  rcases stages k with ⟨g,_⟩ | ⟨j,h,good,bad,_⟩
  · exact (no g).elim
  obtain ⟨i,⟨a,b⟩,_,v⟩ := failure_signal j good bad
  have e := anchored_signal i a
  rw [b] at e
  have w := deadline_mono (show 2*j+4 ≤ 2*k+4 by omega)
  have r := past_flag e (trap_flag _) (u:=t-1) (by omega) (by omega)
  rw [show t=t-1+1 by omega,IntegerTape.run_add,r] at path
  have eq : m=sounding (2*j+3) := Option.some.inj (path.symm.trans (move_once _))
  rw [eq]
  refine ⟨rfl,rfl,Bool.eq_false_iff.mpr ?_⟩
  intro v
  have := (sound_bit (2*j+3) (2*k+4)).mp v
  omega

theorem through (n : Nat) (lo : 4 ≤ n) (even : n%2=0)
    (m : Machine) (path : IntegerTape.run IntegerTape.seed (deadline n+1) = some m) :
    (m.state=M ∧ m.head=1 ∧ m.cell (n+3) = false) ↔
    ∃ j : Nat, 4 ≤ j ∧ j%2=0 ∧ j ≤ n ∧ ¬ HasPair j := by
  let k := (n-4)/2
  have e : 2*k+4=n := by unfold k; omega
  have f := one_bit k (deadline n+1) m (by rw [e]; omega) (by unfold deadline; omega) path
  rw [e] at f
  rw [f]
  constructor
  · intro no
    rcases stages k with ⟨g,_⟩ | ⟨j,le,_,bad,_⟩
    · exact (no g).elim
    exact ⟨2*j+4,by omega,by omega,by omega,bad⟩
  · rintro ⟨j,ge,ev,le,bad⟩ ok
    have h := ok ((j-4)/2) (by omega)
    rw [show 2*((j-4)/2)+4=j by omega] at h
    exact bad h

#print axioms even_ticks
#print axioms finite_threshold
#print axioms single_readout
#print axioms alarm_iff
#print axioms one_bit
#print axioms through
end GoldbachBounce.Clock
