import GoldbachReadout

/- The 18-state blank machine uses E on a zero exactly once.  Hence after
   initialization E and M may share the same instruction pair. -/
namespace GoldbachBounce.Merge
open State Clock
open IntegerTape (Machine Action perform rule embed)

def Safe (m : Machine) := m.state = E → m.cell m.head = true

theorem large {x : Config} {t : Nat} (f : Guarded.run start t = some x)
    (lo : 30 ≤ t) : 10 ≤ Guarded.width x := by
  rw [← Nat.add_sub_of_le lo,Guarded.run_add,startRun] at f
  change Guarded.run (pair 2 2) (t-30) = some x at f
  have : 9 < Guarded.width x := (Guarded.history f 9).mpr (.inl (by decide))
  omega

theorem early {t : Nat} {m : Machine} (i : Nat) (lt : t < (checkpoint i).time)
    (e : IntegerTape.run IntegerTape.seed t = some m) (lo : 30 ≤ t) : Safe m := by
  obtain ⟨y,g,f⟩ := Guarded.split (valid i).2.2.2 (Nat.le_of_lt lt)
  have sz := large g lo
  rw [start_eq,Guarded.physical g] at e
  cases Option.some.inj e
  obtain ⟨k,h⟩ : ∃ k, (checkpoint i).time-t=k+1 := ⟨(checkpoint i).time-t-1,by omega⟩
  rw [h,Guarded.run,Guarded.step] at f
  split at f
  · contradiction
  split at f
  · contradiction
  rename_i ok
  rcases y with ⟨s,l,r⟩
  intro st
  change s = E at st
  subst s
  let v := Guarded.pos ⟨E,l,r⟩
  change IntegerTape.symbol l r (v-v) = true
  rw [Int.sub_self]
  change r.headD false = true
  simp [Guarded.width] at sz
  cases r with
  | nil => simp [Guarded.offPattern] at ok; simp at sz; omega
  | cons a r =>
    cases a
    · simp [Guarded.offPattern] at ok
    · rfl

theorem reachable (t : Nat) (m : Machine) (e : IntegerTape.run IntegerTape.seed t = some m) :
    30 ≤ t → Safe m := by
  intro lo
  rcases stages (6*t+1) with ⟨ok,_⟩ | ⟨j,_,prev,bad,_⟩
  · obtain ⟨i,_,h,_⟩ := stage_start (6*t+1) (fun a le => ok a (by omega))
    unfold floorTime clock at h
    exact early i (by omega) e lo
  obtain ⟨i,⟨a,b⟩,_⟩ := failure_signal _ prev bad
  by_cases u : t < (checkpoint i).time
  · exact early i u e lo
  have p := anchored i
  rw [a,b] at p
  by_cases h : t = (checkpoint i).time
  · rw [h,p] at e
    cases Option.some.inj e
    simp [Safe,IntegerTape.embed,pair]
  by_cases h' : t = (checkpoint i).time+1
  · rw [h',IntegerTape.run_add,p] at e
    change IntegerTape.run (embed 0 (pair 1 _)) 1 = some m at e
    rw [IntegerTape.run_embed] at e
    cases Option.some.inj e
    intro _
    rfl
  have par := checkpoint_even i
  have w := anchored_signal i a
  by_cases even : t%2 = 0
  · have l := past_flag w (trap_flag _) (u:=t) (by omega) even
    cases Option.some.inj (e.symm.trans l)
    simp [Safe,IntegerTape.embed,trap]
  have l := past_flag w (trap_flag _) (u:=t-1) (by omega) (by omega)
  rw [show t=t-1+1 by omega,IntegerTape.run_add,l] at e
  cases Option.some.inj (e.symm.trans (move_once _))
  simp [Safe,sounding,IntegerTape.embed]

theorem first (t : Nat) (m : Machine) (e : IntegerTape.run IntegerTape.seed t = some m) :
    (m.state = E ∧ m.cell m.head = false) ↔ t = 3 := by
  by_cases lo : 30 ≤ t
  · have h := reachable _ _ e lo
    constructor
    · rintro ⟨s,b⟩
      rw [h s] at b
      contradiction
    · omega
  have f : ∀ j : Fin 30,
        ((IntegerTape.track GoldbachBounce.seed 0 j.val).map
          (fun v => (v.2.state, v.2.right.headD false)) = some (E,false) ↔ j.val = 3) := by
    decide +kernel
  have h := f ⟨t,by omega⟩
  change (IntegerTape.track _ _ t).map _ = _ ↔ t = 3 at h
  rw [IntegerTape.seed_eq, IntegerTape.run_embed] at e
  cases g : IntegerTape.track GoldbachBounce.seed 0 t with
  | none => rw [g] at e; contradiction
  | some v =>
    rw [g] at e h
    cases Option.some.inj e
    change (v.2.state = E ∧ IntegerTape.symbol _ _ (v.1-v.1) = false) ↔ _
    rw [Int.sub_self]
    change (v.2.state = E ∧ v.2.right.headD false = false) ↔ _
    simpa using h

end GoldbachBounce.Merge
