import GoldbachBounce

/- A clock for the 18-state blank cycle machine. All times below
   are transitions of GoldbachBounce.run. A quotient and remainder
   account for any number of sweeps of the moving mark at once. -/
namespace GoldbachBounce.Clock
open State
/- The auxiliary run refuses to step off the left end of the stored
   list. Its successful runs also run on the original two-way tape.
   It also excludes M at coordinate 1, a position used only by the failure cycle.
   We fix the physical origin two cells to the right of this end. -/
namespace Guarded
-- A reset passes through J0, P0, P0, P1. A cut uses C0 followed by P1.
-- Reject other contexts to certify which redirects preserve the trace.
def offPattern (c : Config) : Bool :=
  match c.state with
  -- E0 is used exactly at the blank boot, before the first pair.
  | E => !c.right.headD false && (c.left.length != 3 || !c.right.isEmpty)
  | J => !c.right.headD false && c.left.headD false
  | C => !c.right.headD false && !c.left.headD false
  | P => !c.right.headD false && (c.left.headD false != c.right.tail.headD false)
  | _ => false

def step (c : Config) : Option Config :=
  if c.state = M ∧ c.left.length < 4 then none else
  if offPattern c then none else
  (IntegerTape.rule c.state (c.right.headD false)).bind fun a =>
    match a.move with
    | .right => some (IntegerTape.shift c a)
    | .left => match c.left with
      | [] => none
      | _::_ => some (IntegerTape.shift c a)

def run (c : Config) : Nat → Option Config
  | 0 => some c
  | n+1 => (step c).bind (fun d => run d n)

theorem run_add (c : Config) (a b : Nat) :
    run c (a+b) = (run c a).bind (fun d => run d b) := by
  induction a generalizing c with
  | zero => simp [run]
  | succ n ih =>
    rw [Nat.succ_add, run, run]
    cases step c with
    | none => rfl
    | some d => exact ih d

theorem chain {x y z : Config} {m n t : Nat}
    (h : run x m = some y) (g : run y n = some z) (time : m+n = t) :
    run x t = some z := by
  rw [← time, run_add, h]
  exact g


def pos (c : Config) : Int := (c.left.length : Int) - 2

theorem simulate (x y : Config) (n : Nat) (e : run x n = some y) :
    IntegerTape.track x (pos x) n = some (pos y, y) := by
  induction n generalizing x with
  | zero =>
    change some x = some y at e
    cases Option.some.inj e
    rfl
  | succ n ih =>
    rw [run,step] at e
    split at e
    · contradiction
    rw [IntegerTape.track]
    split at e
    · contradiction
    cases h : IntegerTape.rule x.state (x.right.headD false) with
    | none => rw [h] at e; contradiction
    | some a =>
      rw [h] at e
      suffices f : run (IntegerTape.shift x a) n = some y ∧
          IntegerTape.move a (pos x) = pos (IntegerTape.shift x a) by
        change IntegerTape.track _ (IntegerTape.move a (pos x)) _ = _
        rw [f.2]
        exact ih _ f.1
      rcases a with ⟨w,d,s⟩
      cases d with
      | right => exact ⟨e,by simp [pos, IntegerTape.move,IntegerTape.shift]; omega⟩
      | left =>
        rcases x with ⟨v, l, r⟩
        cases l with
        | nil => contradiction
        | cons a l => exact ⟨e,by simp [pos, IntegerTape.move,IntegerTape.shift]; omega⟩

theorem physical {x y : Config} {n : Nat} (e : run x n = some y) :
    IntegerTape.run (IntegerTape.embed (pos x) x) n =
        some (IntegerTape.embed (pos y) y) := by
  rw [IntegerTape.run_embed,simulate _ _ _ e]
  rfl

theorem ordinary {x y : Config} {n : Nat} (e : run x n = some y) :
    GoldbachBounce.run x n = some y := by
  rw [← IntegerTape.track_config x (pos x),simulate _ _ _ e]
  rfl

theorem sweepR {s : State} {a b : Bool}
    (h : ∀ l r, step ⟨s,l,a::r⟩ = some ⟨s,b::l,r⟩)
    (k : Nat) (l r : Tape) :
    run ⟨s,l,List.replicate k a ++ r⟩ k = some ⟨s,List.replicate k b ++ l,r⟩ := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, run, h]
    simpa [rep_add] using ih (b::l)

theorem sweepL {s : State} {a b : Bool}
    (h : ∀ l r, l ≠ [] → step ⟨s,l,a::r⟩ = some (lookL s l (b::r)))
    (k : Nat) (l r : Tape) (ok : l ≠ [] := by simp [ones]) :
    run (lookL s (List.replicate k a ++ l) r) k =
      some (lookL s l (List.replicate k b ++ r)) := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, run]
    change (step ⟨s,_,a::r⟩).bind _ = _
    rw [h _ _ (by simp [ok])]
    simpa [rep_add] using ih (b::r)

abbrev At (t : Nat) (x y : Config) := run x t = some y

theorem via {x y z : Config} {m n t : Nat}
    (a : At m x y) (b : At n y z) (e : m+n = t) : At t x z := chain a b e

theorem firstTrial (e : Nat) (l r : Tape) : At (e+3) (entry (e+2) l r) (trial e 0 l r) := by
  have h := sweepR (s:=B) (a:=true) (b:=false) (fun _ _ => rfl)
    e (false::true::true::false::l) (false::r)
  change run _ e = some ⟨B,zeros e (false::true::true::false::l),_⟩ at h
  rw [zeroEnd] at h
  exact chain (m:=3) (by rfl) h (by omega)

theorem m_allowed (l r : Tape) (h : 4 ≤ l.length) :
    step ⟨M,l,r⟩ = some (IntegerTape.shift ⟨M,l,r⟩
      (if r.headD false then ⟨true,.right,B⟩ else ⟨false,.left,G⟩)) := by
  unfold step
  rw [ite_eq_right (by change ¬(M=M ∧ l.length < 4); omega)]
  cases l with
  | nil => simp at h
  | cons w l =>
    cases r with
    | nil => rfl
    | cons a r => cases a <;> rfl

theorem startPass (e t : Nat) (l r : Tape) (hl : 1 ≤ l.length) :
    At (e+4) (trial e t l r) (pass 0 e 1 t l r) := by
  have h := sweepL (s:=G) (a:=false) (b:=true) (fun l _ h => by cases l <;> first | contradiction | rfl)
    e (ones (t+2) (false::l)) (false::false::r)
  exact chain (m:=2) (by
    change run ⟨M,zeros e (ones (t+2) (false::l)),false::false::r⟩ 1 = _
    rw [run,m_allowed _ _ (by simp [zeros,ones]; omega)]
    rfl) (chain h (n:=2) (by cases t <;> rfl) rfl) (by omega)

theorem backToI (a b s t : Nat) (l r : Tape) (hl : 1 ≤ l.length) :
    At (b+s+3) ⟨M,zeros b (true :: zeros s (ones (t+1) (false::l))),
          false :: ones a (false::r)⟩ (pass a b (s+1) t l r) := by
  have g := sweepL (s:=G) (a:=false) (b:=true) (fun l _ h => by cases l <;> first | contradiction | rfl)
    b (true::zeros s (ones (t+1) (false::l))) (false::ones a (false::r))
  have h := sweepL (s:=H) (a:=false) (b:=true) (fun l _ h => by cases l <;> first | contradiction | rfl)
    s (ones (t+1) (false::l)) (false::ones b (false::ones a (false::r)))
  exact chain (m:=1) (by
    rw [run,m_allowed _ _ (by simp [zeros,ones]; omega)]
    rfl) (chain g (chain (m:=1) (by cases s <;> rfl)
    (chain h (n:=1) (by cases t <;> rfl) rfl) rfl) rfl) (by omega)

theorem shiftMark (a b s t : Nat) (l r : Tape) (hl : 1 ≤ l.length) :
    At (2*s+2*b+7) (pass a (b+1) s (t+1) l r) (pass (a+1) b (s+1) t l r) := by
  have u := sweepR (s:=L) (a:=true) (b:=false) (fun _ _ => rfl)
    s (ones (t+1) (false::l)) (false::ones (b+1) (false::ones a (false::r)))
  have v := sweepR (s:=F) (a:=true) (b:=false) (fun _ _ => rfl)
    (b+1) (true::zeros s (ones (t+1) (false::l))) (false::ones a (false::r))
  refine via (m:=s+b+4) ?_ (backToI (a+1) b s t l r hl) (by omega)
  exact chain (m:=1) (by rfl) (chain u (chain (m:=1) (by rfl)
    (chain v (n:=1) (by rfl) rfl) rfl) rfl) (by omega)

theorem wrapMark (a s t : Nat) (l r : Tape) (hl : 1 ≤ l.length) (hs : 1 ≤ s) :
    At (2*s+2*a+9) (pass a 0 s (t+1) l r) (pass 0 a (s+1) t l r) := by
  have u := sweepR (s:=L) (a:=true) (b:=false) (fun _ _ => rfl)
    s (ones (t+1) (false::l)) (false::false::ones a (false::r))
  have v := sweepR (s:=B) (a:=true) (b:=false) (fun _ _ => rfl)
    a (false::true::zeros s (ones (t+1) (false::l))) (false::r)
  change run _ a = some ⟨B,zeros a (false::true::zeros s (ones (t+1) (false::l))),_⟩ at v
  rw [zeroEnd] at v
  refine via (m:=s+a+6) ?_ (backToI 0 a s t l r hl) (by omega)
  exact chain (m:=1) (by rfl) (chain u (chain (m:=4) (by
    change run ⟨M,zeros s (ones (t+1) (false::l)),true::true::ones a (false::r)⟩ 2 = _
    rw [run,m_allowed _ _ (by simp [zeros,ones]; omega)]
    rfl)
    (chain v (n:=1) (by rfl) rfl) rfl) rfl) (by omega)

theorem exitPass (a s : Nat) (l r : Tape) :
    At (s+3) (pass a 0 s 0 l r) ⟨D, ones (s+2) (false::l), ones a (false::r)⟩ := by
  have h := sweepR (s:=A) (a:=true) (b:=true) (fun _ _ => rfl)
    s (false::l) (false::false::ones a (false::r))
  exact chain (m:=1) (by rfl) (chain h (n:=2) (by rfl) rfl) (by omega)

theorem nextTrial (a b s : Nat) (l r : Tape) :
    At (a+b+s+4) (pass a (b+1) s 0 l r) (trial (a+b) s l r) := by
  have h := sweepR (s:=A) (a:=true) (b:=true) (fun _ _ => rfl)
    s (false::l) (false::ones (b+1) (false::ones a (false::r)))
  have g := sweepR (s:=N) (a:=true) (b:=false) (fun _ _ => rfl)
    b (ones (s+2) (false::l)) (false::ones a (false::r))
  have f := sweepR (s:=B) (a:=true) (b:=false) (fun _ _ => rfl)
    a (zeros (b+1) (ones (s+2) (false::l))) (false::r)
  change run _ a = some ⟨B,zeros a (zeros (b+1) (ones (s+2) (false::l))),_⟩ at f
  have combine (x y : Nat) (v : Tape) : zeros x (zeros y v) = zeros (x+y) v := by
    simp only [zeros, rep_add, List.append_assoc]
  rw [combine] at f
  exact chain (m:=1) (by rfl) (chain h (chain (m:=2) (by rfl)
    (chain g (chain (m:=1) (by rfl) f rfl) rfl) rfl) rfl) (by omega)

theorem rewind (u a : Nat) (l r : Tape) (ok : l ≠ [] := by simp [ones]) :
    At (u+2) ⟨D,ones u (false::l),ones (a+1) r⟩
      (lookL D l (false :: ones (u+(a+1)) r)) := by
  have g := sweepL (s:=Q) (a:=true) (b:=true) (fun l _ h => by cases l <;> first | contradiction | rfl)
    u (false::l) (ones (a+1) r)
  rw [← join u (a+1) r]
  cases l with
  | nil => contradiction
  | cons w l => exact chain (m:=1) (by cases u <;> rfl) (chain g (n:=1) (by rfl) rfl) (by omega)

theorem homeLeft (p q : Nat) :
    At (p+2) (lookL D (ones (p+1) [false,false]) (false::ones (q+1) [false])) (home p q) := by
  have h := rewind p 0 [false] (false::ones (q+1) [false])
  exact h

theorem advance (p q : Nat) : At (2*p+8) (home (p+1) q) (pair p (q+1)) := by
  have h := sweepR (s:=C) (a:=true) (b:=true) (fun _ _ => rfl)
    (p+1) [false,false,false] (false::ones (q+1) [false])
  have g := sweepL (s:=R) (a:=true) (b:=true) (fun l _ h => by cases l <;> first | contradiction | rfl)
    p [false,false,false] (false::ones (q+1+1) [false])
  exact chain (m:=3) (by rfl) (chain h (chain (m:=2) (by cases p <;> rfl)
    (chain g (n:=2) (by rfl) rfl) rfl) rfl) (by omega)

theorem reset (p q : Nat) :
    At (3*(p+q)+17) ⟨D,ones (q+1) (false::ones (p+1) [false,false]),[false]⟩
      (pair (p+q) 2) := by
  have g := sweepL (s:=R) (a:=true) (b:=true) (fun l _ h => by cases l <;> first | contradiction | rfl)
    q (false::ones (p+1) [false,false]) [false,true,true,false]
  have h := rewind p (q+1) [false] [false,true,true,false]
  rw [show p+(q+1+1) = p+q+1+1 by omega] at h
  refine via (via (chain (m:=6) (by cases q <;> rfl) (chain g (n:=1) (by rfl) rfl) rfl) h rfl) (advance (p+q) 1) (by omega)


end Guarded

-- i is the number of moves of the remainder marker, e+1 is the divisor.
def block (d q r i : Nat) := d*(q+1)*(d*q+2*r) + 2*d*q + 5*i + 2*q
def marks (e i : Nat) := block (e+1) (i/(e+1)) (i%(e+1)) i

theorem regular (e i : Nat) (edge : i%(e+1) ≠ e) :
    marks e (i+1) = marks e i + (2*(i+1)+2*(e-(i%(e+1)+1))+7) := by
  have lo := Nat.mod_lt i (show 0 < e+1 by omega)
  have eq := Nat.mod_add_div i (e+1)
  have div : (i+1)/(e+1) = i/(e+1) := by
    rw [show i+1 = i%(e+1)+1+(e+1)*(i/(e+1)) by omega,
      Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega),Nat.zero_add]
  have rem : (i+1)%(e+1) = i%(e+1)+1 := by
    rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt (by omega)]
  have cancel : e-(i%(e+1)+1) + i%(e+1) + 1 = e := by omega
  unfold marks block
  rw [rem,div]
  generalize i%(e+1) = r, i/(e+1) = q at *
  generalize e-(r+1) = b at *
  grind

theorem wrap (e i : Nat) (edge : i%(e+1) = e) :
    marks e (i+1) = marks e i + (2*(i+1)+2*e+9) := by
  have eq := Nat.mod_add_div i (e+1)
  rw [edge] at eq
  have div : (i+1)/(e+1) = i/(e+1)+1 := by
    rw [show i+1 = e+1+(e+1)*(i/(e+1)) by omega,
      Nat.add_mul_div_left _ _ (by omega),Nat.div_self (by omega),Nat.add_comm]
  have rem : (i+1)%(e+1) = 0 := by
    rw [← Nat.mod_add_mod,edge,Nat.mod_self]
  unfold marks block
  rw [rem,div,edge]
  generalize i/(e+1) = q at *
  grind

namespace Guarded

theorem manyPass (e i t : Nat) (l r : Tape) (hl : 1 ≤ l.length) :
    At (marks e i) (pass 0 e 1 (t+i) l r)
      (pass (i%(e+1)) (e-i%(e+1)) (i+1) t l r) := by
  induction i generalizing t with
  | zero => simp [At,marks,block,run]
  | succ i ih =>
    rw [show t+(i+1) = (t+1)+i by omega]
    have hi := Nat.mod_lt i (show 0 < e+1 by omega)
    by_cases edge : i%(e+1) = e
    · have h := ih (t+1)
      rw [edge,Nat.sub_self] at h
      rw [wrap _ _ edge,← Nat.mod_add_mod i (e+1) 1,edge,Nat.mod_self,Nat.sub_zero]
      exact via h (wrapMark _ _ _ _ _ hl (by omega)) rfl
    have h := ih (t+1)
    rw [show e-i%(e+1) = e-(i%(e+1)+1)+1 by omega] at h
    rw [regular _ _ edge,← Nat.mod_add_mod i (e+1) 1,
        Nat.mod_eq_of_lt (show i%(e+1)+1 < e+1 by omega)]
    exact via h (shiftMark _ _ _ _ _ _ hl) rfl

theorem finishPass (e t : Nat) (l r : Tape) (hl : 1 ≤ l.length) :
    At (e+4+marks e t) (trial e t l r)
      (pass (t%(e+1)) (e-t%(e+1)) (t+1) 0 l r) := by
  have h := manyPass e t 0 l r hl
  rw [Nat.zero_add] at h
  exact via (startPass e t l r hl) h rfl

end Guarded


-- The contribution of a potential divisor d to the block cost.
-- Its last iteration is shorter by d-1 if d divides n.
def fee (n d : Nat) :=
  let h := (n-1)/d
  let r := (n-1)%d
  d*h*(d*(h-1)+2*(r+1)) + 6*(n-d) + 2*(h-1)

theorem fee_eq (e t : Nat) :
    fee (e+t+2) (e+1) = 2*e+t+8+marks e t := by
  have div : (e+t+2-1)/(e+1) = t/(e+1)+1 := by
    rw [show e+t+2-1 = t+(e+1) by omega,Nat.add_div_right _ (by omega)]
  have rem : (e+t+2-1)%(e+1) = t%(e+1) := by
    rw [show e+t+2-1 = t+(e+1) by omega,Nat.add_mod_right]
  unfold fee marks block
  simp only [div,rem,Nat.add_sub_cancel,show e+t+2-(e+1) = t+1 by omega]
  grind

def series (n d : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => fee n (d+i) + series n d i

namespace Guarded

-- Assume we know the largest proper divisor a+1.  The machine
-- still has to check all larger remaining candidates.
theorem trials (a m t n : Nat) (sz : a+m+t+2 = n)
    (yes : a+1 ∣ n) (no : ∀ k, a+1 < k → k < n → ¬ k ∣ n) (l r : Tape) (hl : 1 ≤ l.length) :
    ∃ steps, steps+a = series n (a+1) (m+1) ∧
      At steps (trial (a+m) t l r)
        ⟨D,ones (n+1-a) (false::l),ones a (false::r)⟩ := by
  induction m generalizing t with
  | zero =>
    change a+t+2 = n at sz
    have edge := (divides a t).mp (by rw [sz]; exact yes)
    have f := finishPass a t l r hl
    rw [edge,Nat.sub_self] at f
    have x := exitPass a (t+1) l r
    rw [show t+1+2 = n+1-a by omega] at x
    refine ⟨_,?_, via f x rfl⟩
    rw [series,series,Nat.add_zero (a+1),← sz,fee_eq]
    omega
  | succ m ih =>
    let e := a+m
    have size : e+1+t+2 = n := sz
    have edge : t%(e+1+1) ≠ e+1 := by
      intro b
      exact no (e+1+1) (by unfold e; omega) (by omega)
        (by rw [← size, divides]; exact b)
    have rem := Nat.mod_lt t (show 0 < e+1+1 by omega)
    have f := finishPass (e+1) t l r hl
    rw [show e+1-t%(e+1+1) = (e-t%(e+1+1))+1 by omega] at f
    have g := nextTrial (t%(e+1+1)) (e-t%(e+1+1)) (t+1) l r
    rw [show t%(e+1+1)+(e-t%(e+1+1)) = e by omega] at g
    obtain ⟨s,h,c⟩ := ih (t+1) (by omega)
    refine ⟨_,?_, via f (via g c rfl) rfl⟩
    rw [series,show a+1+(m+1) = e+1+1 by unfold e; omega,
        ← size,fee_eq]
    rw [size]
    omega

end Guarded

def Greatest (n d : Nat) :=
  1 ≤ d ∧ d < n ∧ d ∣ n ∧ ∀ k, d < k → k < n → ¬ k ∣ n

theorem prime (n d : Nat) (w : Greatest n d) : IsPrime n ↔ d = 1 := by
  obtain ⟨lo,hi,dv,no⟩ := w
  constructor
  · intro p
    apply Classical.byContradiction
    intro h
    exact p.2 d (by omega) hi dv
  · rintro rfl
    exact ⟨by omega,fun k ge lt => no k (by omega) lt⟩

def cost (n d : Nat) := n+2-d + series n d (n-d)

namespace Guarded

theorem check (n d : Nat) (w : Greatest n d) (l r : Tape) (hl : 1 ≤ l.length) :
    At (cost n d) (entry n l r)
      ⟨D,ones (n+2-d) (false::l),ones (d-1) (false::r)⟩ := by
  obtain ⟨lo,hi,dv,no⟩ := w
  obtain ⟨a,rfl⟩ : ∃ a,d=a+1 := ⟨d-1,by omega⟩
  obtain ⟨m,rfl⟩ : ∃ m,n=a+m+2 := ⟨n-a-2,by omega⟩
  obtain ⟨s,h,g⟩ := trials a m 0 (a+m+2) rfl dv no l r hl
  rw [Nat.add_sub_cancel,show a+m+2+2-(a+1) = a+m+2+1-a by omega]
  refine via (firstTrial (a+m) l r) g ?_
  unfold cost
  rw [show a+m+2-(a+1) = m+1 by omega]
  omega


end Guarded

-- A simple, total computation of the highest proper divisor.
-- A faster implementation need only supply a proof of Greatest.
def scan (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => if k+1 ∣ n then k+1 else scan n k

theorem scan_spec (n k : Nat) (pos : 1 ≤ k) :
    1 ≤ scan n k ∧ scan n k ≤ k ∧ scan n k ∣ n ∧
    ∀ i, scan n k < i → i ≤ k → ¬ i ∣ n := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [scan]
    split
    · exact ⟨by omega,by omega,by assumption,by intro i hi h; omega⟩
    · rename_i no
      have h : k ≥ 1 := by
        by_cases z : k = 0
        · subst k; exact False.elim (no (Nat.one_dvd _))
        omega
      obtain ⟨a,b,c,d⟩ := ih h
      refine ⟨a,by omega,c,?_⟩
      intro i hi le
      by_cases e : i = k+1
      · rw [e]; exact no
      exact d i hi (by omega)

def factor (n : Nat) := scan n (n-1)

theorem correct (n : Nat) (h : 2 ≤ n) : Greatest n (factor n) := by
  obtain ⟨a,b,c,d⟩ := scan_spec n (n-1) (by omega)
  exact ⟨a,by unfold factor; omega,c,fun i hi lt => d i hi (by omega)⟩

def ticks (p q d e : Nat) :=
  if d = 1 then
    if e = 1 then cost p d + cost q e + 3*(p+q)+18
    else cost p d + cost q e + 3*p + (q+2-e)+11
  else cost p d + 2*p + (p+2-d)+8

def target (p q d e : Nat) :=
  if d = 1 ∧ e = 1 then pair (p+q) 2 else pair (p-1) (q+1)

namespace Guarded

theorem pairTime (p q d e : Nat) (a : Greatest p d) (b : Greatest q e) :
    At (ticks p q d e) (pair p q) (target p q d e) := by
  have hp : 2 ≤ p := Nat.le_trans (Nat.succ_le_succ a.1) a.2.1
  have go : At (2*p+6) (home p q) (pair (p-1) (q+1)) := by
    have g := advance (p-1) q
    rw [show p-1+1=p by omega,show 2*(p-1)+8 = 2*p+6 by omega] at g
    exact g
  have path := check p d a [false] (ones (q+1) [false]) (by decide)
  unfold ticks target
  by_cases hd : d=1
  · subst d
    rw [show p+2-1=p+1 by omega] at path
    have pass : At (cost p 1 + 1) (pair p q)
        (entry q (ones (p+1) [false,false]) []) := via path (n:=1) (by rfl) rfl
    have r := check q e b (ones (p+1) [false,false]) [] (by simp [ones])
    by_cases he : e=1
    · subst e
      rw [show q+2-1=q+1 by omega] at r
      simp only [ite_true,and_self]
      exact via pass (via r (reset p q) rfl) (by omega)
    have he' := b.1
    have sz := b.2.1
    have h := rewind (q+2-e) (e-2) (ones (p+1) [false,false]) [false]
    rw [show q+2-e+(e-2+1)=q+1 by omega, show e-2+1=e-1 by omega] at h
    simp only [ite_true,he,ite_false,and_false]
    exact via pass (via r (via h (via (homeLeft p q) go rfl) rfl) rfl) (by omega)
  · have hd' := a.1
    have sz := a.2.1
    have h := rewind (p+2-d) (d-2) [false] (false::ones (q+1) [false])
    rw [show p+2-d+(d-2+1)=p+1 by omega, show d-2+1=d-1 by omega] at h
    simp only [hd,ite_false,false_and]
    exact via path (via h go rfl) (by omega)


end Guarded

-- Versions usable directly with the original machine.
abbrev At (t : Nat) (x y : Config) := run x t = some y

theorem check (n d : Nat) (w : Greatest n d) (l r : Tape) (hl : 1 ≤ l.length) :
    At (cost n d) (entry n l r)
      ⟨D,ones (n+2-d) (false::l),ones (d-1) (false::r)⟩ :=
  Guarded.ordinary (Guarded.check n d w l r hl)

theorem pairTime (p q d e : Nat) (a : Greatest p d) (b : Greatest q e) :
    At (ticks p q d e) (pair p q) (target p q d e) :=
  Guarded.ordinary (Guarded.pairTime p q d e a b)

-- Arithmetic of a quotient block. Grouping consecutive d with fixed h
-- is optional; it changes neither the summands nor the transition count.
theorem expanded (n d h : Nat) (lo : 1 ≤ d) (hi : d < n)
    (q : (n-1)/d = h) :
    fee n d + h*(h+1)*(d*d) + 6*d + 2 = (6*n + 2*h) + 2*n*h*d := by
  have hz : 1 ≤ h := by
    rw [← q, Nat.le_div_iff_mul_le (by omega)]
    omega
  have eq := Nat.mod_add_div (n-1) d
  unfold fee
  rw [q] at eq
  simp only [q]
  generalize (n-1)%d = r at *
  have x : r+d*h+1=n := by omega
  have y : n-d+d = n := by omega
  have z : h-1+1 = h := by omega
  generalize n-d = t, h-1 = k at *
  grind

def first (k : Nat) := k*(k+1)
def second (k : Nat) := k*(k+1)*(2*k+1)

theorem first_step (k : Nat) : first (k+1) = first k + 2*(k+1) := by
  unfold first; grind
theorem second_step (k : Nat) : second (k+1) = second k + 6*((k+1)*(k+1)) := by
  unfold second; grind

theorem grouped (n b h m : Nat) (lt : b+m < n)
    (q : ∀ i, b < i → i ≤ b+m → (n-1)/i = h) :
    6*series n (b+1) m + h*(h+1)*second (b+m) + 18*first (b+m) +
      12*m + 6*n*h*first b =
    6*(6*n + 2*h)*m + 6*n*h*first (b+m) +
      h*(h+1)*second b + 18*first b := by
  induction m with
  | zero => simp only [series, Nat.add_zero]; grind
  | succ m ih =>
    have e := expanded n (b+m+1) h (by omega) lt (q _ (by omega) (by omega))
    have a := ih (by omega) (by intro i gt le; exact q i gt (by omega))
    rw [series,show b+1+m = b+m+1 by omega,show b+(m+1) = b+m+1 by omega,
        first_step,second_step]
    generalize series n (b+1) m = u, fee n (b+m+1) = v,
        first (b+m) = f, second (b+m) = g, first b = x, second b = y at *
    grind

-- Iterate one macro at a time. Reaching p=1 freezes the checkpoint,
-- not the Turing machine; the two-step cycle follows two steps later.
structure Point where
  time : Nat
  p : Nat
  q : Nat
  deriving DecidableEq, Repr

def jump (v : Point) : Point :=
  if v.p < 2 then v else
    let d := factor v.p
    let e := factor v.q
    let t := v.time + ticks v.p v.q d e
    if d = 1 ∧ e = 1 then ⟨t,v.p+v.q,2⟩ else ⟨t,v.p-1,v.q+1⟩
def start : Config := ⟨R, [false,false], []⟩

theorem start_eq : IntegerTape.seed = IntegerTape.embed (Guarded.pos start) start := by
  change IntegerTape.Machine.mk R 0 _ = IntegerTape.Machine.mk R 0 _
  congr 1
  funext i
  change false = IntegerTape.symbol [false,false] [] (i-0)
  rw [Int.sub_zero]
  cases i with
  | ofNat n => simp [IntegerTape.symbol]
  | negSucc n =>
    cases n with
    | zero => rfl
    | succ n => cases n <;> simp [IntegerTape.symbol, IntegerTape.read]

theorem startRun : Guarded.run start 30 = some (pair 2 2) := by decide +kernel

def Valid (v : Point) := 1 ≤ v.p ∧ 2 ≤ v.q ∧ At v.time seed (pair v.p v.q) ∧ Guarded.At v.time start (pair v.p v.q)

theorem jump_valid (v : Point) (good : Valid v) : Valid (jump v) := by
  unfold jump
  split
  · exact good
  rename_i hp
  obtain ⟨_,hq,path,safe⟩ := good
  have a := correct v.p (Nat.le_of_not_lt hp)
  have b := correct v.q hq
  have g := Guarded.pairTime _ _ _ _ a b
  unfold target at g
  dsimp only
  split <;> rename_i c
  · rw [ite_eq_left c] at g
    exact ⟨by simp; omega,Nat.le_refl _,chain path (Guarded.ordinary g) rfl,Guarded.via safe g rfl⟩
  · rw [ite_eq_right c] at g
    exact ⟨by simp; omega,by simp; omega,chain path (Guarded.ordinary g) rfl,Guarded.via safe g rfl⟩

def checkpoint : Nat → Point
  | 0 => ⟨30,2,2⟩
  | i+1 => jump (checkpoint i)

theorem valid (i : Nat) : Valid (checkpoint i) := by
  induction i with
  | zero => exact ⟨by decide,by decide,boot,startRun⟩
  | succ _ ih => exact jump_valid _ ih

theorem blank_time (i : Nat) :
    run seed (checkpoint i).time = some (pair (checkpoint i).p (checkpoint i).q) :=
  (valid i).2.2.1

theorem signal_time (i : Nat) (e : (checkpoint i).p = 1) :
    run seed ((checkpoint i).time+2) = some (trap (checkpoint i).q) := by
  have g := blank_time i
  rw [e] at g
  exact chain g (boundary _) rfl

theorem anchored (i : Nat) :
    IntegerTape.run IntegerTape.seed (checkpoint i).time =
      some (IntegerTape.embed 0 (pair (checkpoint i).p (checkpoint i).q)) := by
  rw [start_eq]
  exact Guarded.physical (valid i).2.2.2

theorem physical_time (i : Nat) :
    ∃ h, IntegerTape.run IntegerTape.seed (checkpoint i).time =
      some (IntegerTape.embed h (pair (checkpoint i).p (checkpoint i).q)) :=
  ⟨0,anchored i⟩

theorem anchored_signal (i : Nat) (e : (checkpoint i).p = 1) :
    IntegerTape.run IntegerTape.seed ((checkpoint i).time + 2) =
      some (IntegerTape.embed 2 (trap (checkpoint i).q)) := by
  have g := (valid i).2.2.2
  rw [e] at g
  rw [start_eq]
  exact Guarded.physical (Guarded.via g (n:=2) (y:=pair 1 (checkpoint i).q)
    (z:=trap (checkpoint i).q) (by rfl) rfl)

set_option maxRecDepth 4096 in
theorem example14 : run seed 2560 = some (pair 12 2) := by
  have h : checkpoint 11 = ⟨2560,12,2⟩ := by decide +kernel
  have e := blank_time 11
  rw [h] at e
  exact e

end GoldbachBounce.Clock
