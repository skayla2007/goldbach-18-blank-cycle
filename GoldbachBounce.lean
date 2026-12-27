import Std

/- An 18-state blank binary single-tape machine. A counterexample
   triggers a two-step cycle. All 36 instructions are defined.
   The division and rewind arguments adapt GoldbachShort and GoldbachMark. -/
namespace GoldbachBounce

inductive State
  | A | B | C | D | E | F | G | H | I | J | K | L | M | N | O | P | Q | R
  deriving Repr, DecidableEq
open State
abbrev Tape := List Bool

structure Config where
  state : State
  left : Tape   -- nearest neighbour first
  right : Tape  -- starts at the head, both lists are padded by zeros
  deriving Repr, DecidableEq

def step (c : Config) : Option Config :=
  let goL := fun w s => some (Config.mk s c.left.tail
    (c.left.headD false :: w :: c.right.tail))
  let goR := fun w s => some (Config.mk s (w :: c.left) c.right.tail)
  match c.state, c.right.headD false with
  | A, false => goR true K  | A, true => goR true A
  | B, false => goL false M  | B, true => goR false B
  | C, false => goL true P  | C, true => goR true C
  | D, false => goR false O  | D, true => goL true Q
  | E, false => goR true I  | E, true => goR true B
  | F, false => goL true M  | F, true => goR false F
  | G, false => goL true G  | G, true => goL false H
  | H, false => goL true H  | H, true => goL true I
  | I, false => goR false A  | I, true => goR true L
  | J, false => goL false P  | J, true => goR false C
  | K, false => goR true D  | K, true => goR true N
  | L, false => goR true F  | L, true => goR false L
  | M, false => goL false G  | M, true => goR true B
  | N, false => goR false B  | N, true => goR false N
  | O, false => goR false J  | O, true => goR true E
  | P, false => goL true P  | P, true => goL false R
  | Q, false => goL false D  | Q, true => goL true Q
  | R, false => goL true D  | R, true => goL true R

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

def Goes (x y : Config) := ∃ t, run x t = some y

theorem Goes.trans {x y z : Config} (h : Goes x y) (g : Goes y z) : Goes x z := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨u,hu⟩ := g
  exact ⟨_,chain ht hu rfl⟩

theorem rep_add (k m : Nat) (b : Bool) :
    List.replicate (k+m) b = List.replicate k b ++ List.replicate m b := by
  induction k with
  | zero => rw [Nat.zero_add]; rfl
  | succ k ih =>
    rw [Nat.succ_add]
    exact congrArg (List.cons b) ih

def ones (k : Nat) (r : Tape) := List.replicate k true ++ r
def zeros (k : Nat) (r : Tape) := List.replicate k false ++ r
theorem join (a b : Nat) (r : Tape) :
    ones a (ones b r) = ones (a+b) r := by simp only [ones, rep_add, List.append_assoc]
theorem one (k : Nat) (r : Tape) :
    ones (k+1) r = true :: ones k r := by simp [ones, List.replicate_succ]
theorem zero (k : Nat) (r : Tape) :
    zeros (k+1) r = false :: zeros k r := by simp [zeros, List.replicate_succ]
theorem oneEnd (k : Nat) (r : Tape) :
    ones k (true :: r) = ones (k+1) r := join k 1 r
theorem zeroEnd (k : Nat) (r : Tape) :
    zeros k (false :: r) = zeros (k+1) r := by simp [zeros, rep_add]

-- Place the head on the first element of l, with the implicit blank if needed.
def lookL (s : State) (l r : Tape) : Config := ⟨s,l.tail,l.headD false :: r⟩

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
    (h : ∀ l r, step ⟨s,l,a::r⟩ = some (lookL s l (b::r)))
    (k : Nat) (l r : Tape) :
    run (lookL s (List.replicate k a ++ l) r) k =
      some (lookL s l (List.replicate k b ++ r)) := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, run]
    change (step ⟨s,_,a::r⟩).bind _ = _
    rw [h]
    simpa [rep_add] using ih (b::r)

def seed : Config := ⟨R,[],[]⟩
def pair (p q : Nat) : Config := ⟨O,[false,false],ones (p+1) (false :: ones (q+1) [false])⟩

-- Test n=e+t+2 for divisibility by d=e+1. The first pass has t=0.
def trial (e t : Nat) (l r : Tape) : Config :=
  ⟨B,zeros (e+1) (ones (t+2) (false::l)),false::r⟩

def entry (n : Nat) (l r : Tape) : Config :=
  ⟨O,false :: l,ones (n+1) (false::r)⟩

-- The moving mark divides a+b+1 cells. One pass consumes t cells on the left.
def pass (a b s t : Nat) (l r : Tape) : Config :=
  lookL I (ones t (false::l)) (ones s (false::ones b (false::ones a (false::r))))

theorem firstTrial (e : Nat) (l r : Tape) : Goes (entry (e+2) l r) (trial e 0 l r) := by
  have h := sweepR (s:=B) (a:=true) (b:=false) (fun _ _ => rfl)
    e (false::true::true::false::l) (false::r)
  change run _ e = some ⟨B,zeros e (false::true::true::false::l),_⟩ at h
  rw [zeroEnd] at h
  exact ⟨_,chain (m:=3) (by rfl) h rfl⟩

theorem startPass (e t : Nat) (l r : Tape) :
    Goes (trial e t l r) (pass 0 e 1 t l r) := by
  have h := sweepL (s:=G) (a:=false) (b:=true) (fun _ _ => rfl)
    e (ones (t+2) (false::l)) (false::false::r)
  exact ⟨_,chain (m:=2) (by rfl) (chain h (n:=2) (by rfl) rfl) rfl⟩

theorem backToI (a b s t : Nat) (l r : Tape) :
    Goes ⟨M,zeros b (true :: zeros s (ones (t+1) (false::l))),
          false :: ones a (false::r)⟩ (pass a b (s+1) t l r) := by
  have g := sweepL (s:=G) (a:=false) (b:=true) (fun _ _ => rfl)
    b (true::zeros s (ones (t+1) (false::l))) (false::ones a (false::r))
  have h := sweepL (s:=H) (a:=false) (b:=true) (fun _ _ => rfl)
    s (ones (t+1) (false::l)) (false::ones b (false::ones a (false::r)))
  exact ⟨_,chain (m:=1) (by rfl) (chain g (chain (m:=1) (by rfl)
    (chain h (n:=1) (by rfl) rfl) rfl) rfl) rfl⟩

theorem shiftMark (a b s t : Nat) (l r : Tape) :
    Goes (pass a (b+1) s (t+1) l r) (pass (a+1) b (s+1) t l r) := by
  have u := sweepR (s:=L) (a:=true) (b:=false) (fun _ _ => rfl)
    s (ones (t+1) (false::l)) (false::ones (b+1) (false::ones a (false::r)))
  have v := sweepR (s:=F) (a:=true) (b:=false) (fun _ _ => rfl)
    (b+1) (true::zeros s (ones (t+1) (false::l))) (false::ones a (false::r))
  apply Goes.trans _ (backToI (a+1) b s t l r)
  exact ⟨_,chain (m:=1) (by rfl) (chain u (chain (m:=1) (by rfl)
    (chain v (n:=1) (by rfl) rfl) rfl) rfl) rfl⟩

theorem wrapMark (a s t : Nat) (l r : Tape) :
    Goes (pass a 0 s (t+1) l r) (pass 0 a (s+1) t l r) := by
  have u := sweepR (s:=L) (a:=true) (b:=false) (fun _ _ => rfl)
    s (ones (t+1) (false::l)) (false::false::ones a (false::r))
  have v := sweepR (s:=B) (a:=true) (b:=false) (fun _ _ => rfl)
    a (false::true::zeros s (ones (t+1) (false::l))) (false::r)
  change run _ a = some ⟨B,zeros a (false::true::zeros s (ones (t+1) (false::l))),_⟩ at v
  rw [zeroEnd] at v
  apply Goes.trans _ (backToI 0 a s t l r)
  exact ⟨_,chain (m:=1) (by rfl) (chain u (chain (m:=4) (by rfl)
    (chain v (n:=1) (by rfl) rfl) rfl) rfl) rfl⟩

theorem manyPass (e i t : Nat) (l r : Tape) :
    Goes (pass 0 e 1 (t+i) l r)
      (pass (i%(e+1)) (e-i%(e+1)) (i+1) t l r) := by
  induction i generalizing t with
  | zero => simp [Goes]; exact ⟨0,rfl⟩
  | succ i ih =>
    rw [show t+(i+1) = (t+1)+i by omega]
    apply (ih (t+1)).trans
    have hi := Nat.mod_lt i (show 0 < e+1 by omega)
    rw [← Nat.mod_add_mod i (e+1) 1]
    by_cases edge : i%(e+1) = e
    · rw [edge, Nat.sub_self, Nat.mod_self, Nat.sub_zero]
      exact wrapMark _ _ _ _ _
    rw [Nat.mod_eq_of_lt (show i%(e+1)+1 < e+1 by omega),
      show e-i%(e+1) = e-(i%(e+1)+1)+1 by omega]
    exact shiftMark _ _ _ _ _ _

theorem finishPass (e t : Nat) (l r : Tape) :
    Goes (trial e t l r) (pass (t%(e+1)) (e-t%(e+1)) (t+1) 0 l r) := by
  have h := manyPass e t 0 l r
  rw [Nat.zero_add] at h
  exact (startPass e t l r).trans h

theorem exitPass (a s : Nat) (l r : Tape) :
    Goes (pass a 0 s 0 l r) ⟨D, ones (s+2) (false::l), ones a (false::r)⟩ := by
  have h := sweepR (s:=A) (a:=true) (b:=true) (fun _ _ => rfl)
    s (false::l) (false::false::ones a (false::r))
  exact ⟨_,chain (m:=1) (by rfl) (chain h (n:=2) (by rfl) rfl) rfl⟩

theorem nextTrial (a b s : Nat) (l r : Tape) :
    Goes (pass a (b+1) s 0 l r) (trial (a+b) s l r) := by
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
  exact ⟨_,chain (m:=1) (by rfl) (chain h (chain (m:=2) (by rfl)
    (chain g (chain (m:=1) (by rfl) f rfl) rfl) rfl) rfl) rfl⟩

theorem divides (e t : Nat) : e+1 ∣ e+t+2 ↔ t%(e+1) = e := by
  rw [Nat.dvd_iff_mod_eq_zero, show e+t+2 = e+1+(t+1) by omega,
    Nat.add_mod_left, ← Nat.mod_add_mod t (e+1) 1]
  have h := Nat.mod_lt t (show 0 < e+1 by omega)
  by_cases edge : t%(e+1) = e
  · rw [edge, Nat.mod_self]; exact iff_of_true rfl rfl
  rw [Nat.mod_eq_of_lt (show t%(e+1)+1 < e+1 by omega)]
  omega

def IsPrime (n : Nat) := 2 ≤ n ∧ ∀ d, 2 ≤ d → d < n → ¬ d ∣ n

-- D sees a zero precisely when the only remaining divisor was 1.
theorem trials (e t n : Nat) (eq : e+t+2 = n)
    (tested : ∀ d, e+1 < d → d < n → ¬ d ∣ n) (l r : Tape) :
    ∃ u a, u+a = n+1 ∧ (a=0 ↔ IsPrime n) ∧
      Goes (trial e t l r) ⟨D,ones u (false::l),ones a (false::r)⟩ := by
  induction e generalizing t with
  | zero =>
    have h := finishPass 0 t l r
    rw [show t%(0+1) = 0 from Nat.mod_one t] at h
    exact ⟨t+3,0,by omega,iff_of_true rfl ⟨by omega,fun d ge lt => tested d (by omega) lt⟩,
      h.trans (exitPass 0 (t+1) l r)⟩
  | succ e ih =>
    have h := finishPass (e+1) t l r
    by_cases edge : t%(e+1+1) = e+1
    · rw [edge, Nat.sub_self] at h
      have no : ¬ IsPrime n := by
        intro hp
        apply hp.2 (e+1+1) (by omega) (by omega)
        rw [← eq]
        exact (divides _ _).mpr edge
      exact ⟨t+3,e+1,by omega,iff_of_false (by omega) no,h.trans (exitPass _ _ _ _)⟩
    have next : ∀ d, e+1 < d → d < n → ¬ d ∣ n := by
      intro d gt lt
      by_cases hd : d = e+1+1
      · rw [hd, ← eq, divides]; exact edge
      exact tested d (by omega) lt
    have rem := Nat.mod_lt t (show 0 < e+1+1 by omega)
    have move := nextTrial (t%(e+1+1)) (e-t%(e+1+1)) (t+1) l r
    rw [show t%(e+1+1)+(e-t%(e+1+1)) = e by omega] at move
    rw [show e+1-t%(e+1+1) = (e-t%(e+1+1))+1 by omega] at h
    obtain ⟨u,a,sz,p,g⟩ := ih (t+1) (by omega) next
    exact ⟨u,a,sz,p,h.trans (move.trans g)⟩

theorem check (n : Nat) (hn : 2 ≤ n) (l r : Tape) :
    (IsPrime n ∧ Goes (entry n l r) ⟨D,ones (n+1) (false::l),false::r⟩) ∨
    (¬ IsPrime n ∧ ∃ u a, u+(a+1) = n+1 ∧
      Goes (entry n l r) ⟨D,ones u (false::l),ones (a+1) (false::r)⟩) := by
  obtain ⟨e, rfl⟩ : ∃ e, n=e+2 := ⟨n-2,by omega⟩
  obtain ⟨u,a,sz,prime,path⟩ := trials e 0 (e+2) rfl (by intro d gt lt; omega) l r
  have go := (firstTrial e l r).trans path
  cases a with
  | zero =>
    rw [show u = e+2+1 by omega] at go
    exact Or.inl ⟨prime.mp rfl,go⟩
  | succ a => exact Or.inr ⟨fun hp => Nat.succ_ne_zero _ (prime.mpr hp),u,a,sz,go⟩

-- Rewind a block. Starting inside it, come out one cell left of its left zero.
theorem rewind (u a : Nat) (l r : Tape) :
    Goes ⟨D,ones u (false::l),ones (a+1) r⟩
      (lookL D l (false :: ones (u+(a+1)) r)) := by
  have g := sweepL (s:=Q) (a:=true) (b:=true) (fun _ _ => rfl)
    u (false::l) (ones (a+1) r)
  rw [← join u (a+1) r]
  exact ⟨_,chain (m:=1) (by rfl) (chain g (n:=1) (by rfl) rfl) rfl⟩

def home (p q : Nat) : Config :=
  ⟨D,[],false::false::ones (p+1) (false::ones (q+1) [false])⟩

theorem homeLeft (p q : Nat) :
    Goes (lookL D (ones (p+1) [false,false]) (false::ones (q+1) [false])) (home p q) := by
  have h := rewind p 0 [false] (false::ones (q+1) [false])
  exact h

-- J erases the first bit. C finds the middle zero. C0 fills it and P1 cuts the new gap.
theorem advance (p q : Nat) : Goes (home (p+1) q) (pair p (q+1)) := by
  have h := sweepR (s:=C) (a:=true) (b:=true) (fun _ _ => rfl)
    (p+1) [false,false,false] (false::ones (q+1) [false])
  have g := sweepL (s:=R) (a:=true) (b:=true) (fun _ _ => rfl)
    p [false,false,false] (false::ones (q+1+1) [false])
  exact ⟨_,chain (m:=3) (by rfl) (chain h (chain (m:=2) (by rfl)
    (chain g (n:=2) (by rfl) rfl) rfl) rfl) rfl⟩

-- After both tests succeeded, extend the word by two, replacing the last 1
-- by a zero. Filling the old separator reduces this to home (p+q+1) 1.
theorem reset (p q : Nat) :
    Goes ⟨D,ones (q+1) (false::ones (p+1) [false,false]),[false]⟩
      (pair (p+q) 2) := by
  have g := sweepL (s:=R) (a:=true) (b:=true) (fun _ _ => rfl)
    q (false::ones (p+1) [false,false]) [false,true,true,false]
  have h := rewind p (q+1) [false] [false,true,true,false]
  rw [show p+(q+1+1) = p+q+1+1 by omega] at h
  apply Goes.trans _ (advance (p+q) 1)
  apply Goes.trans _ h
  exact ⟨_,chain (m:=6) (by rfl) (chain g (n:=1) (by rfl) rfl) rfl⟩

theorem testPair (p q : Nat) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    (IsPrime p ∧ IsPrime q ∧ Goes (pair p q) (pair (p+q) 2)) ∨
    (¬ (IsPrime p ∧ IsPrime q) ∧ Goes (pair p q) (pair (p-1) (q+1))) := by
  have go : Goes (home p q) (pair (p-1) (q+1)) := by
    have g := advance (p-1) q
    rw [show p-1+1=p by omega] at g
    exact g
  rcases check p hp [false] (ones (q+1) [false]) with ⟨left,path⟩ | ⟨no,u,a,sz,path⟩
  · have passed : Goes (pair p q) (entry q (ones (p+1) [false,false]) []) :=
      path.trans ⟨1,rfl⟩
    rcases check q hq (ones (p+1) [false,false]) [] with ⟨right,r⟩ | ⟨no,u,a,sz,r⟩
    · exact Or.inl ⟨left,right,passed.trans (r.trans (reset p q))⟩
    · have h := rewind u a (ones (p+1) [false,false]) [false]
      rw [sz] at h
      exact Or.inr ⟨fun yes => no yes.2,
        passed.trans (r.trans (h.trans ((homeLeft p q).trans go)))⟩
  · have h := rewind u a [false] (false::ones (q+1) [false])
    rw [sz] at h
    exact Or.inr ⟨fun yes => no yes.1, path.trans (h.trans go)⟩

theorem boot : run seed 30 = some (pair 2 2) := by decide +kernel

-- At p = 1 the two instructions B0 and M1 simply undo each other.
def trap (q : Nat) : Config :=
  ⟨B,[true,true,false,false],false::ones (q+1) [false]⟩

theorem boundary (q : Nat) : run (pair 1 q) 2 = some (trap q) := by rfl

theorem bounce (q : Nat) : run (trap q) 2 = some (trap q) := by rfl

def Trapped (c : Config) := ∃ q, Goes c (trap q)

theorem liftTrap {c d : Config} (h : Goes c d) (endp : Trapped d) : Trapped c := by
  obtain ⟨q,hq⟩ := endp
  exact ⟨q,h.trans hq⟩

def Available (p q : Nat) :=
  ∃ a b, IsPrime a ∧ IsPrime b ∧ a+b = p+q ∧ a ≤ p

def HasPair (n : Nat) := ∃ a b, IsPrime a ∧ IsPrime b ∧ a+b = n
def Goldbach := ∀ k : Nat, HasPair (2*k+4)

theorem search (p q : Nat) (hp : 1 ≤ p) (hq : 2 ≤ q) :
    (Available p q ∧ Goes (pair p q) (pair (p+q) 2)) ∨
    (¬ Available p q ∧ Trapped (pair p q)) := by
  induction p generalizing q with
  | zero => omega
  | succ p ih =>
    by_cases last : p = 0
    · subst p
      refine Or.inr ⟨?_,q,2,boundary q⟩
      rintro ⟨a,b,⟨ha,_⟩,_,_,le⟩
      omega
    rcases testPair (p+1) q (by omega) hq with ⟨l,r,g⟩ | ⟨yes,g⟩
    · exact Or.inl ⟨⟨_,_,l,r,rfl,Nat.le_refl _⟩,g⟩
    have g : Goes (pair (p+1) q) (pair p (q+1)) := g
    rcases ih (q+1) (by omega) (by omega) with h | h
    · obtain ⟨⟨a,b,ha,hb,e,le⟩,path⟩ := h
      rw [show p+(q+1) = p+1+q by omega] at path
      exact Or.inl ⟨⟨a,b,ha,hb,by omega,by omega⟩, g.trans path⟩
    · obtain ⟨na,hit⟩ := h
      refine Or.inr ⟨?_,liftTrap g hit⟩
      rintro ⟨a,b,ha,hb,e,le⟩
      have diff : a ≠ p+1 := by
        intro he
        have he' : b = q := by omega
        exact yes ⟨he ▸ ha, he' ▸ hb⟩
      exact na ⟨a,b,ha,hb,by omega,by omega⟩

def stage (k : Nat) := pair (2*k+2) 2

theorem stageStep (k : Nat) :
    (HasPair (2*k+4) ∧ Goes (stage k) (stage (k+1))) ∨
    (¬ HasPair (2*k+4) ∧ Trapped (stage k)) := by
  rcases search (2*k+2) 2 (by omega) (by omega) with h | h
  · obtain ⟨⟨a,b,ha,hb,e,_⟩,t,ht⟩ := h
    refine Or.inl ⟨⟨a,b,ha,hb,e⟩,t,?_⟩
    unfold stage
    rw [show 2*(k+1)+2 = 2*k+4 by omega]
    exact ht
  · refine Or.inr ⟨?_, h.2⟩
    rintro ⟨a,b,ha,hb,e⟩
    have := hb.1
    exact h.1 ⟨a,b,ha,hb,e,by omega⟩

theorem allStages (good : Goldbach) (k : Nat) : Goes seed (stage k) := by
  induction k with
  | zero => exact ⟨30,boot⟩
  | succ k ih =>
    rcases stageStep k with ⟨_,h⟩ | ⟨bad,_⟩
    · exact ih.trans h
    · exact (bad (good k)).elim

theorem failure (bad : ¬ Goldbach) : Trapped seed := by
  apply Classical.byContradiction
  intro no
  have reach : ∀ k, Goes seed (stage k) := by
    intro k
    induction k with
    | zero => exact ⟨30,boot⟩
    | succ k ih =>
      rcases stageStep k with ⟨_,h⟩ | ⟨_,hit⟩
      · exact ih.trans h
      · exact (no (liftTrap ih hit)).elim
  apply bad
  intro k
  rcases stageStep k with ⟨ok,_⟩ | ⟨_,hit⟩
  · exact ok
  · exact (no (liftTrap (reach k) hit)).elim

theorem neverHalts (c : Config) (n : Nat) : run c n ≠ none := by
  induction n generalizing c with
  | zero => simp [run]
  | succ n ih =>
    obtain ⟨next,h⟩ : ∃ d, step c = some d := by
      unfold step
      cases c.state <;> cases c.right.headD false <;> exact ⟨_,rfl⟩
    rw [run, h]
    exact ih next

-- Every possible instruction is already needed in the first 161 steps.
def key (c : Config) : State × Bool := (c.state, c.right.headD false)
def visits (c : Config) : Nat → List (State × Bool)
  | 0 => []
  | t+1 => key c :: ((step c).map (fun d => visits d t)).getD []

theorem noSpare (s : State) (v : Bool) : (s,v) ∈ visits seed 161 := by
  cases s <;> cases v <;> decide +kernel

def FirstStop (f : State × Bool → Bool) (c : Config) : Nat → Prop
  | 0 => False
  | n+1 => f (key c) = true ∨ ∃ d, step c = some d ∧ FirstStop f d n

theorem visitsStop (f : State × Bool → Bool) (c : Config) (t : Nat) (k : State × Bool)
    (seen : k ∈ visits c t) (blocked : f k = true) : FirstStop f c t := by
  induction t generalizing c with
  | zero => simp [visits] at seen
  | succ t ih =>
    rw [visits,List.mem_cons] at seen
    rw [FirstStop]
    rcases seen with h | h
    · exact .inl (h ▸ blocked)
    · cases e : step c with
      | none => simp [e] at h
      | some d =>
        rw [e] at h
        exact .inr ⟨d,rfl,ih d h⟩

theorem haltOnlyEdits (f : State × Bool → Bool) (h : ∃ k, f k = true) :
    FirstStop f seed 161 := by
  obtain ⟨⟨s,v⟩,hit⟩ := h
  exact visitsStop f _ _ (s,v) (noSpare s v) hit

end GoldbachBounce

namespace GoldbachBounce.IntegerTape
open GoldbachBounce (State Config Tape)
open GoldbachBounce.State

inductive Direction where
  | left | right

structure Action where
  write : Bool
  move : Direction
  nextState : State

def rule : State → Bool → Option Action
  | A, false => some ⟨true, .right, K⟩
  | A, true => some ⟨true, .right, A⟩
  | B, false => some ⟨false, .left, M⟩
  | B, true => some ⟨false, .right, B⟩
  | C, false => some ⟨true, .left, P⟩
  | C, true => some ⟨true, .right, C⟩
  | D, false => some ⟨false, .right, O⟩
  | D, true => some ⟨true, .left, Q⟩
  | E, false => some ⟨true, .right, I⟩
  | E, true => some ⟨true, .right, B⟩
  | F, false => some ⟨true, .left, M⟩
  | F, true => some ⟨false, .right, F⟩
  | G, false => some ⟨true, .left, G⟩
  | G, true => some ⟨false, .left, H⟩
  | H, false => some ⟨true, .left, H⟩
  | H, true => some ⟨true, .left, I⟩
  | I, false => some ⟨false, .right, A⟩
  | I, true => some ⟨true, .right, L⟩
  | J, false => some ⟨false, .left, P⟩
  | J, true => some ⟨false, .right, C⟩
  | K, false => some ⟨true, .right, D⟩
  | K, true => some ⟨true, .right, N⟩
  | L, false => some ⟨true, .right, F⟩
  | L, true => some ⟨false, .right, L⟩
  | M, false => some ⟨false, .left, G⟩
  | M, true => some ⟨true, .right, B⟩
  | N, false => some ⟨false, .right, B⟩
  | N, true => some ⟨false, .right, N⟩
  | O, false => some ⟨false, .right, J⟩
  | O, true => some ⟨true, .right, E⟩
  | P, false => some ⟨true, .left, P⟩
  | P, true => some ⟨false, .left, R⟩
  | Q, false => some ⟨false, .left, D⟩
  | Q, true => some ⟨true, .left, Q⟩
  | R, false => some ⟨true, .left, D⟩
  | R, true => some ⟨true, .left, R⟩

structure Machine where
  state : State
  head : Int
  cell : Int → Bool

def move (a : Action) (h : Int) : Int :=
  match a.move with
  | .left => h-1
  | .right => h+1

def perform (m : Machine) (a : Action) : Machine :=
  ⟨a.nextState, move a m.head, fun i => if i = m.head then a.write else m.cell i⟩

def step (m : Machine) : Option Machine :=
  (rule m.state (m.cell m.head)).map (perform m)

def run (m : Machine) : Nat → Option Machine
  | 0 => some m
  | n+1 => (step m).bind (fun m' => run m' n)

def Halts (m : Machine) := ∃ n, run m n = none
def seed : Machine := ⟨R, 0, fun _ => false⟩

-- Convert the two finite lists, with implicit zero padding, to one tape.
def read (l : Tape) : Nat → Bool
  | 0 => l.headD false
  | n+1 => read l.tail n

@[simp] theorem read_nil (n : Nat) : read [] n = false := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

def symbol (l r : Tape) : Int → Bool
  | .ofNat n => read r n
  | .negSucc n => read l n

def embed (h : Int) (c : Config) : Machine :=
  ⟨c.state, h, fun i => symbol c.left c.right (i-h)⟩

def shift (c : Config) (a : Action) : Config :=
  match a.move with
  | .left => ⟨a.nextState, c.left.tail, c.left.headD false :: a.write :: c.right.tail⟩
  | .right => ⟨a.nextState, a.write :: c.left, c.right.tail⟩

theorem table_agrees (c : Config) :
    GoldbachBounce.step c = (rule c.state (c.right.headD false)).map (shift c) := by
  unfold GoldbachBounce.step
  cases c.state <;> cases c.right.headD false <;> rfl

theorem left_cells (l r : Tape) (w : Bool) (z : Int) :
    symbol l.tail (l.headD false :: w :: r.tail) (z+1) =
      if z = 0 then w else symbol l r z := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n =>
      rfl
  | negSucc n =>
    rw [ite_eq_right (by omega)]
    cases n with
    | zero => rfl
    | succ n =>
      rw [show Int.negSucc (n+1)+1 = Int.negSucc n by omega]
      rfl

theorem right_cells (l r : Tape) (w : Bool) (z : Int) :
    symbol (w :: l) r.tail (z-1) =
      if z = 0 then w else symbol l r z := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [show Int.ofNat (n+1) - 1 = Int.ofNat n by
        change (n : Int) + 1 - 1 = (n : Int)
        omega]
      rfl
  | negSucc n =>
    rw [ite_eq_right (by omega), show Int.negSucc n - 1 = Int.negSucc (n+1) by omega]
    rfl

theorem perform_embed (a : Action) (c : Config) (h : Int) :
    perform (embed h c) a = embed (move a h) (shift c a) := by
  rcases a with ⟨w,dir,s⟩
  cases dir <;> simp only [perform, embed, move, shift, Machine.mk.injEq, true_and]
  · funext i
    rw [show i - (h - 1) = (i-h)+1 by omega, left_cells]
    simp only [Int.sub_eq_zero]
    rfl
  · funext i
    rw [show i - (h + 1) = (i-h)-1 by omega, right_cells]
    simp only [Int.sub_eq_zero]
    rfl

-- A finite representation which also tracks the absolute head coordinate.
def track (c : Config) (h : Int) : Nat → Option (Int × Config)
  | 0 => some (h, c)
  | n+1 => (rule c.state (c.right.headD false)).bind fun a =>
      track (shift c a) (move a h) n

theorem run_embed (c : Config) (h : Int) (n : Nat) :
    run (embed h c) n = (track c h n).map (fun v => embed v.1 v.2) := by
  induction n generalizing c h with
  | zero => rfl
  | succ n ih =>
    rw [run, step, track]
    have head : (embed h c).cell (embed h c).head = c.right.headD false := by
      change symbol c.left c.right (h-h) = _
      rw [Int.sub_self]
      rfl
    rw [head]
    change ((rule c.state (c.right.headD false)).map _).bind _ = _
    cases rule c.state (c.right.headD false) with
    | none => rfl
    | some a =>
      change run (perform (embed h c) a) n = _
      rw [perform_embed]
      exact ih _ _

theorem track_config (c : Config) (h : Int) (n : Nat) :
    (track c h n).map Prod.snd = GoldbachBounce.run c n := by
  induction n generalizing c h with
  | zero => rfl
  | succ n ih =>
    rw [track, GoldbachBounce.run, table_agrees]
    cases rule c.state (c.right.headD false) with
    | none => rfl
    | some a => exact ih (shift c a) (move a h)

theorem run_eq (c : Config) (h : Int) (n : Nat) :
    run (embed h c) n = none ↔ GoldbachBounce.run c n = none := by
  rw [run_embed, ← track_config c h n]
  cases track c h n <;> simp

theorem seed_eq : seed = embed 0 GoldbachBounce.seed := by
  change Machine.mk R 0 _ = Machine.mk R 0 _
  congr 1
  funext i
  change false = symbol [] [] (i-0)
  rw [Int.sub_zero]
  cases i <;> simp [symbol]

theorem boot : run seed 30 = some (embed 0 (pair 2 2)) := by
  have h : track GoldbachBounce.seed 0 30 = some (0, pair 2 2) := by decide +kernel
  rw [seed_eq, run_embed, h]
  rfl

theorem neverHalts : ¬ Halts seed := by
  rintro ⟨t,ht⟩
  rw [seed_eq,run_eq] at ht
  exact GoldbachBounce.neverHalts _ _ ht

theorem transport {c : Config} (go : Goes GoldbachBounce.seed c) :
    ∃ t h, run seed t = some (embed h c) := by
  obtain ⟨t,ht⟩ := go
  rw [seed_eq]
  rw [← track_config _ 0] at ht
  cases eq : track GoldbachBounce.seed 0 t with
  | none => rw [eq] at ht; contradiction
  | some v =>
    rcases v with ⟨h,d⟩
    rw [eq] at ht
    change some d = some c at ht
    cases Option.some.inj ht
    exact ⟨t,h,by rw [run_embed,eq]; rfl⟩

theorem run_add (c : Machine) (a b : Nat) :
    run c (a+b) = (run c a).bind (fun d => run d b) := by
  induction a generalizing c with
  | zero => simp [run]
  | succ a ih =>
    rw [Nat.succ_add,run,run]
    cases step c with
    | none => rfl
    | some d => exact ih d

def Repeats := ∃ t p : Nat, 0 < p ∧ run seed t = run seed (t+p)
def TwoCycle := ∃ t : Nat, run seed t = run seed (t+2)
def HitsTrap := ∃ t h q, run seed t = some (embed h (trap q))

theorem twoSteps (h : Int) (q : Nat) :
    run (embed h (trap q)) 2 = some (embed h (trap q)) := by
  rw [run_embed]
  change some (embed (h-1+1) (trap q)) = _
  rw [show h-1+1 = h by omega]

theorem trap_cycle (hit : HitsTrap) : TwoCycle := by
  obtain ⟨t,h,q,ht⟩ := hit
  exact ⟨t,by rw [run_add,ht]; exact (twoSteps h q).symm⟩

theorem period_bound (repeatRun : Repeats) :
    ∃ n, ∀ t, ∃ k < n, run seed t = run seed k := by
  obtain ⟨a,p,pos,loop⟩ := repeatRun
  refine ⟨a+p,?_⟩
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases lt : t < a+p
    · exact ⟨t,lt,rfl⟩
    obtain ⟨k,small,eq⟩ := ih (t-p) (by omega)
    refine ⟨k,small,?_⟩
    rw [← eq]
    have h := congrArg (fun x : Option Machine => x.bind (fun d => run d (t-(a+p)))) loop
    change (run seed a).bind _ = (run seed (a+p)).bind _ at h
    rw [← run_add,← run_add, show a+(t-(a+p))=t-p by omega,
      show a+p+(t-(a+p))=t by omega] at h
    exact h.symm

-- Each step shifts the head by one and can change only the old head cell.
theorem bounds {m : Machine} {t : Nat} (h : run seed t = some m) :
    -(t : Int) ≤ m.head ∧ m.head ≤ t ∧ ∀ i : Int, (t : Int) ≤ i → m.cell i = false := by
  induction t generalizing m with
  | zero =>
    cases Option.some.inj h
    simp [seed]
  | succ t ih =>
    rw [run_add] at h
    cases hx : run seed t with
    | none => rw [hx] at h; contradiction
    | some x =>
      have hx' := ih hx
      rw [hx] at h
      change run x 1 = some m at h
      rw [run,step] at h
      cases ha : rule x.state (x.cell x.head) with
      | none => rw [ha] at h; contradiction
      | some a =>
        rw [ha] at h
        change some (perform x a) = some m at h
        cases Option.some.inj h
        rcases hx' with ⟨lo,hi,clear⟩
        refine ⟨?_,?_,?_⟩
        · change -((t+1 : Nat) : Int) ≤ move a x.head
          cases a with
          | mk w dir s => cases dir <;> simp only [move] <;> omega
        · change move a x.head ≤ ((t+1 : Nat) : Int)
          cases a with
          | mk w dir s => cases dir <;> simp only [move] <;> omega
        · intro i big
          change (if i = x.head then a.write else x.cell i) = false
          rw [ite_eq_right (by omega)]
          exact clear i (by omega)

theorem inside (n i : Nat) (r : Tape) (lt : i < n) :
    read (ones n r) i = true := by
  induction i generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n => rw [one]; rfl
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [one]
      exact ih n (by omega)

def LongBlocks := ∀ n : Nat, ∃ (t : Nat) (m : Machine),
  run seed t = some m ∧ ∀ i : Nat, i < n → m.cell (m.head + i) = true

theorem long_of_goldbach (good : Goldbach) : LongBlocks := by
  intro n
  obtain ⟨t,h,path⟩ := transport (allStages good n)
  refine ⟨t,_,path,?_⟩
  intro i lt
  change symbol _ (ones (2*n+2+1) _) (h+i-h) = true
  rw [show h+i-h = (i : Int) by omega]
  exact inside _ i _ (by omega)

theorem no_repeat_of_long (long : LongBlocks) : ¬ Repeats := by
  intro repeatRun
  obtain ⟨n,finite⟩ := period_bound repeatRun
  obtain ⟨t,m,path,block⟩ := long (2*n+1)
  obtain ⟨k,lt,eq⟩ := finite t
  rw [eq] at path
  obtain ⟨lo,_,clear⟩ := bounds path
  have one := block (2*n) (by omega)
  rw [clear _ (by omega)] at one
  contradiction

theorem hits_iff : HitsTrap ↔ ¬ Goldbach := by
  constructor
  · intro hit good
    obtain ⟨t,eq⟩ := trap_cycle hit
    exact no_repeat_of_long (long_of_goldbach good) ⟨t,2,by decide,eq⟩
  · intro bad
    obtain ⟨q,go⟩ := failure bad
    obtain ⟨t,h,path⟩ := transport go
    exact ⟨t,h,q,path⟩

theorem two_cycle_iff : TwoCycle ↔ ¬ Goldbach := by
  constructor
  · rintro ⟨t,eq⟩ good
    exact no_repeat_of_long (long_of_goldbach good) ⟨t,2,by decide,eq⟩
  · exact fun bad => trap_cycle (hits_iff.mpr bad)

theorem repeats_iff : Repeats ↔ ¬ Goldbach := by
  constructor
  · exact fun same good => no_repeat_of_long (long_of_goldbach good) same
  · intro bad
    obtain ⟨t,eq⟩ := two_cycle_iff.mpr bad
    exact ⟨t,2,by decide,eq⟩

theorem long_iff : LongBlocks ↔ Goldbach := by
  constructor
  · intro long
    exact Classical.byContradiction fun bad => no_repeat_of_long long (repeats_iff.mpr bad)
  · exact long_of_goldbach

-- Only the state and two adjacent bits are needed for an external observer.
-- No test for an adjacent bit is added to the Turing machine.
def Event := ∃ t m, run seed t = some m ∧ m.state = B ∧
  m.cell m.head = false ∧ m.cell (m.head - 1) = true

theorem localBounce (m : Machine) (st : m.state = B)
    (here : m.cell m.head = false) (left : m.cell (m.head - 1) = true) :
    run m 2 = some m := by
  rcases m with ⟨s,h,f⟩
  change s = B at st
  subst s
  change f h = false at here
  change f (h-1) = true at left
  have unchanged (v : Bool) (i : Int) (hv : f i = v) :
      (fun j => if j = i then v else f j) = f := by
    funext j
    split
    · subst j; exact hv.symm
    · rfl
  rw [run,step]
  change ((rule B (f h)).map _).bind _ = _
  rw [here]
  change run ⟨M,h-1,fun j => if j = h then false else f j⟩ 1 = _
  rw [unchanged _ _ here,run,step]
  change ((rule M (f (h-1))).map _).bind _ = _
  rw [left]
  change some (Machine.mk B (h-1+1) (fun j => if j = h-1 then true else f j)) = _
  rw [unchanged _ _ left, show h-1+1 = h by omega]

theorem event_iff : Event ↔ ¬ Goldbach := by
  constructor
  · rintro ⟨t,m,seen,st,here,left⟩
    apply two_cycle_iff.mp
    exact ⟨t,by rw [run_add,seen]; exact (localBounce m st here left).symm⟩
  · intro bad
    obtain ⟨t,h,q,path⟩ := hits_iff.mpr bad
    refine ⟨t,_,path,rfl,?_,?_⟩
    · change symbol _ _ (h-h) = false
      rw [Int.sub_self]
      rfl
    · change symbol _ _ (h-1-h) = true
      rw [show h-1-h = -1 by omega]
      rfl

theorem counterexample_iff : (∃ k, ¬ HasPair (2*k+4)) ↔ Event := by
  rw [event_iff]
  constructor
  · rintro ⟨k,bad⟩ good
    exact bad (good k)
  · intro no
    apply Classical.byContradiction
    intro good
    exact no fun k => Classical.byContradiction fun bad => good ⟨k,bad⟩

end GoldbachBounce.IntegerTape
