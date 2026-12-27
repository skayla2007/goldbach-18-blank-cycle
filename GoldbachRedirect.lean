import GoldbachReadout

/- Three non-isomorphic controls, identical head and tape at every time.
   An auxiliary check on reset contexts is used in the proof only. -/
namespace GoldbachBounce.Redirect
open State Clock
open IntegerTape (Machine Action perform rule embed)

def Pattern (m : Machine) : Prop :=
  let l := m.cell (m.head-1)
  let r := m.cell (m.head+1)
  m.cell m.head = false →
    (m.state = J → l = false) ∧ (m.state = C → l = true) ∧ (m.state = P → l = r)

theorem local_context (x : Config) (h : Int) (g : Guarded.offPattern x = false) :
    Pattern (embed h x) := by
  obtain ⟨s,l,r⟩ := x
  change IntegerTape.symbol _ _ (h-h) = false →
    (s = J → IntegerTape.symbol _ _ (h-1-h) = false) ∧
    (s = C → IntegerTape.symbol _ _ (h-1-h) = true) ∧
    (s = P → IntegerTape.symbol _ _ (h-1-h) = IntegerTape.symbol _ _ (h+1-h))
  rw [Int.sub_self,show h-1-h = -1 by omega,show h+1-h = 1 by omega]
  change r.headD false = false → (s = J → l.headD false = false) ∧
    (s = C → l.headD false = true) ∧ (s = P → l.headD false = r.tail.headD false)
  intro e
  simp at e
  constructor
  · intro j
    subst s
    simp [Guarded.offPattern] at g
    simpa using g e
  constructor
  · intro c
    subst s
    simp [Guarded.offPattern] at g
    simpa using g e
  · intro p
    subst s
    simp [Guarded.offPattern] at g
    simpa using g e

theorem early {t : Nat} {m : Machine} (i : Nat) (lt : t < (checkpoint i).time)
    (e : IntegerTape.run IntegerTape.seed t = some m) : Pattern m := by
  obtain ⟨y,g,f⟩ := Guarded.split (valid i).2.2.2 (Nat.le_of_lt lt)
  rw [start_eq,Guarded.physical g] at e
  cases Option.some.inj e
  apply local_context
  obtain ⟨k,h⟩ : ∃ k, (checkpoint i).time-t=k+1 := ⟨(checkpoint i).time-t-1,by omega⟩
  rw [h,Guarded.run,Guarded.step] at f
  split at f
  · contradiction
  split at f
  · contradiction
  simp_all

theorem reachable (t : Nat) (m : Machine) (e : IntegerTape.run IntegerTape.seed t = some m) :
    Pattern m := by
  rcases stages (6*t+1) with ⟨ok,_⟩ | ⟨j,_,prev,bad,_⟩
  · obtain ⟨i,_,h,_⟩ := stage_start (6*t+1) (fun a le => ok a (by omega))
    unfold floorTime clock at h
    exact early i (by omega) e
  obtain ⟨i,⟨a,b⟩,_⟩ := failure_signal _ prev bad
  by_cases u : t < (checkpoint i).time
  · exact early i u e
  have p := anchored i
  rw [a,b] at p
  by_cases h : t = (checkpoint i).time
  · rw [h,p] at e
    cases Option.some.inj e
    simp [Pattern,IntegerTape.embed,pair]
  by_cases h' : t = (checkpoint i).time+1
  · rw [h',IntegerTape.run_add,p] at e
    change IntegerTape.run (embed 0 (pair 1 _)) 1 = some m at e
    rw [IntegerTape.run_embed] at e
    cases Option.some.inj e
    intro _
    refine ⟨?_,?_,?_⟩ <;> intro no <;> cases no
  have par := checkpoint_even i
  have w := anchored_signal i a
  by_cases even : t%2 = 0
  · have l := past_flag w (trap_flag _) (u:=t) (by omega) even
    cases Option.some.inj (e.symm.trans l)
    simp [Pattern,IntegerTape.embed,trap]
  have l := past_flag w (trap_flag _) (u:=t-1) (by omega) (by omega)
  rw [show t=t-1+1 by omega,IntegerTape.run_add,l] at e
  cases Option.some.inj (e.symm.trans (move_once _))
  simp [Pattern,sounding,IntegerTape.embed]

inductive Variant where
  | original | viaJ | viaP
  deriving DecidableEq
open Variant

def table (v : Variant) (s : State) (b : Bool) : Option Action :=
  match v,s,b with
  | viaJ,J,false => some ⟨false,.left,C⟩
  | viaP,P,false => some ⟨true,.left,C⟩
  | _,_,_ => rule s b

def arrow (v : Variant) (m : Machine) : Option Machine :=
  (table v m.state (m.cell m.head)).map (perform m)

def run (v : Variant) : Nat → Option Machine
  | 0 => some IntegerTape.seed
  | n+1 => (run v n).bind (arrow v)

def label (v : Variant) (s : State) (b r : Bool) : State :=
  if s = P ∧ b = false ∧ ((v = viaJ ∧ r = false) ∨ (v = viaP ∧ r = true))
    then C else s

def changeState (v : Variant) (m : Machine) : Machine :=
  ⟨label v m.state (m.cell m.head) (m.cell (m.head+1)),m.head,m.cell⟩

theorem transfer (v : Variant) (m : Machine) (ok : Pattern m) :
    arrow v (changeState v m) = (IntegerTape.step m).map (changeState v) := by
  obtain ⟨s,h,f⟩ := m
  change (table v (label v s (f h) (f (h+1))) (f h)).map _ =
    ((rule s (f h)).map _).map _
  have ne : h-1 ≠ h := by omega
  have eq : h-1+1 = h := by omega
  change f h = false → (s = J → f (h-1) = false) ∧ (s = C → f (h-1) = true) ∧
    (s = P → f (h-1) = f (h+1)) at ok
  cases s <;> cases b : f h <;> cases v <;>
    first | rfl | skip
  all_goals
    specialize ok b
    cases l : f (h-1) <;> cases r : f (h+1) <;>
      simp [l,r] at ok <;>
      simp [table,changeState,label,perform,rule,IntegerTape.move,l,r,b,ne,eq]

theorem identical (v : Variant) (n : Nat) :
    run v n = (IntegerTape.run IntegerTape.seed n).map (changeState v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run,ih,IntegerTape.run_add]
    cases e : IntegerTape.run IntegerTape.seed n with
    | none => rfl
    | some m =>
      change arrow v (changeState v m) = (IntegerTape.run m 1).map (changeState v)
      rw [transfer v m (reachable n m e),IntegerTape.run]
      cases IntegerTape.step m <;> rfl

end GoldbachBounce.Redirect
