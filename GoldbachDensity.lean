import GoldbachPrimeCount
import GoldbachBounds

/- Cumulative lower bound for the running time of the blank machine.
   The quantification is over actual visits. In particular it makes no
   assumption about infinite continuation or the truth of Goldbach. -/
namespace GoldbachBounce.Density
open Classical Clock
noncomputable section

theorem tally_mono (f : Nat → Nat) {a b : Nat} (h : a ≤ b) : tally f a ≤ tally f b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [tally]; omega

theorem tally_witness (f : Nat → Nat) {a n : Nat} (ha : 0 < a) (le : a ≤ n) :
    f a ≤ tally f n := by
  apply Nat.le_trans _ (tally_mono f le)
  cases a with
  | zero => omega
  | succ a => rw [tally]; omega

theorem tally_linear (f g : Nat → Nat) (a n : Nat) :
    tally (fun i => f i + a * g i) n = tally f n + a * tally g n := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [tally,tally,tally,ih,Nat.mul_add]
    omega

def early (k m : Nat) := tally (fun q => flag q * flag (2*k+4-q)) m

def short (h i m : Nat) := tally (fun r => early (h+r) m) i

theorem early_pos {p q k m : Nat} (a : IsPrime p) (b : IsPrime q)
    (eq : p+q=2*k+4) (le : q ≤ m) : 1 ≤ early k m := by
  have pos := b.1
  have e := tally_witness (fun v => flag v * flag (2*k+4-v)) (by omega : 0<q) le
  rw [show 2*k+4-q = p by omega,flag,flag,ite_eq_left b,ite_eq_left a] at e
  exact e

theorem sparse_column (h i q : Nat) (hq : q ≤ 2*h+4) :
    tally (fun r => flag (2*(h+r)+4-q)) i ≤ count (2*(h+i)+4-q) := by
  induction i with
  | zero => rw [tally]; omega
  | succ i ih =>
    rw [tally]
    have e := tally_mono flag (by omega : 2*(h+i)+4-q ≤ 2*(h+(i+1))+4-q-1)
    unfold count at *
    apply Nat.le_trans (Nat.add_le_add_right (Nat.le_trans ih e) _)
    generalize z : 2*(h+(i+1))+4-q = x
    cases x with
    | zero => omega
    | succ x => rw [tally, Nat.add_sub_cancel]; exact Nat.le_refl _

theorem short_le (h i m : Nat) (hm : m ≤ 2*h+4) :
    short h i m ≤ count m * count (2*(h+i)+4) := by
  induction m with
  | zero =>
    unfold short count early
    simp only [tally, Nat.zero_mul]
    clear hm
    induction i with
    | zero => exact Nat.le_refl _
    | succ i ih => rw [tally]; exact ih
  | succ m ih =>
    have e := sparse_column h i (m+1) hm
    have f := tally_mono flag (Nat.sub_le (2*(h+i)+4) (m+1))
    have g := Nat.mul_le_mul_left (flag (m+1)) (Nat.le_trans e f)
    have z := Nat.add_le_add (ih (by omega)) g
    unfold short early count at *
    simp only [tally, Nat.add_mul] at *
    rw [tally_linear]
    exact z

-- With the parameters below at most half the stages end at q ≤ 2m.
theorem sparse (h m e f : Nat) (lo : 4 ≤ h) (mh : 2*m ≤ h)
    (pe : 2^(2*e) ≤ 4*h+4) (pf : 2^(2*f) ≤ 2*m)
    (fit : 500*m ≤ e*f) (pos : 0<m) : 2 * short h h (2*m) ≤ h := by
  have e1 := count_bound pe
  have e2 := count_bound pf
  have e3 := short_le h h (2*m) (by omega)
  rw [show 2*(h+h)+4 = 4*h+4 by omega] at e3
  have v : e*count (4*h+4) ≤ 25*h := by omega
  have z := Nat.mul_le_mul v e2
  apply Nat.le_of_mul_le_mul_left (c:=e*f) _ (by omega)
  calc
    _ ≤ e*f*(2*(count (2*m)*count (4*h+4))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ e3)
    _ = 2*((e*count (4*h+4))*(f*count (2*m))) := by grind
    _ ≤ 2*(25*h*(5*(2*m))) := Nat.mul_le_mul_left _ z
    _ = 500*m*h := by grind
    _ ≤ _ := Nat.mul_le_mul_right _ fit

theorem ev_low (p h : Nat) (pe : p%2=0) (hp : h ≤ p) (lo : 4 ≤ h) (q : Nat) :
    h^3 ≤ bill p q := by
  obtain ⟨x,eq⟩ : ∃ x, p=2*x := ⟨p/2,by omega⟩
  rw [eq,bill_even _ _ (by omega)]
  apply Nat.le_trans (Nat.pow_le_pow_left (by omega : h≤2*x) 3)
  rw [Nat.mul_pow]
  unfold ev
  omega

-- The right term is even at the start of each two-pair batch.
theorem costly_prefix (k h m : Nat) (lo : 4 ≤ h) (hk : h < k) (mh : 2*m ≤ h)
    (bad : early k (2*m) = 0) (a i p q : Nat)
    (here : Here i p q) (size : p+q = 2*k+4) (hq : 2 ≤ q) (even : q%2=0)
    (fit : q+2*a=2*m+2) (pa : 0 < a) :
    ∃ j, Here j (2*k+3-2*m) (2*m+1) ∧ clock i + a*h^3 ≤ clock j := by
  induction a generalizing i p q with
  | zero => omega
  | succ a ih =>
    have u := ev_low p h (by omega) (by omega) lo q
    obtain ⟨z,w|w⟩ := next_bill _ _ _ here (by omega) hq
    · have := early_pos w.1 w.2.1 size (by omega : q≤2*m)
      omega
    by_cases last : a=0
    · have v : p-1 = 2*k+3-2*m := by omega
      have g : q+1=2*m+1 := by omega
      rw [← v, ← g]
      exact ⟨i+1,w.2,by rw [last]; simp; omega⟩
    obtain ⟨z',w'|w'⟩ := next_bill _ _ _ w.2 (by omega) (by omega)
    · have := early_pos w'.1 w'.2.1 (by omega : p-1+(q+1)=2*k+4) (by omega : q+1≤2*m)
      omega
    obtain ⟨j,wj,c⟩ := ih _ _ _ w'.2 (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [Nat.succ_mul a (h^3)]
    exact ⟨j,wj,by omega⟩

theorem finish_stage {k i p q : Nat} (ok : HasPair (2*k+4))
    (here : Here i p q) (hq : 2 ≤ q) (eq : p+q=2*k+4)
    (clean : ∀ a b, IsPrime a → IsPrime b → a+b=2*k+4 → q ≤ b) :
    ∃ j, Here j (2*k+4) 2 ∧ clock i ≤ clock j := by
  obtain ⟨a,b,f,g,y⟩ := ok
  have w : ∃ a b, IsPrime a ∧ IsPrime b ∧ a+b=2*k+4 ∧ b≤a ∧ a≤p := by
    by_cases ab : b≤a
    · have := clean a b f g y
      exact ⟨a,b,f,g,y,ab,by omega⟩
    have := clean b a g f (by omega)
    exact ⟨b,a,g,f,by omega,by omega,by omega⟩
  obtain ⟨j,hj,v,_⟩ := success_bound _ _ _ _ here hq eq w
  exact ⟨j,hj,by omega⟩

theorem stage_cost (k h m : Nat) (lo : 4 ≤ h) (hk : h < k) (mh : 2*m ≤ h)
    (pos : 0<m) (ok : HasPair (2*k+4)) (i : Nat) (here : Here i (2*k+2) 2) :
    ∃ j, Here j (2*k+4) 2 ∧
      clock i + m*h^3 ≤ clock j + early k (2*m) * (m*h^3) := by
  by_cases bad : early k (2*m) = 0
  · obtain ⟨a,z,c⟩ := costly_prefix _ _ _ lo hk mh bad m _ _ _ here rfl
      (by decide) (by decide) (by omega) pos
    have clean : ∀ x y, IsPrime x → IsPrime y → x+y=2*k+4 → 2*m+1 ≤ y := by
      intro x y px py xy
      by_cases small : y≤2*m
      · have := early_pos px py xy small
        omega
      omega
    obtain ⟨j,w,v⟩ := finish_stage ok z (by omega) (by omega) clean
    exact ⟨j,w,by omega⟩
  obtain ⟨j,w,v⟩ := finish_stage ok here (by omega) rfl
    (fun _ _ _ py _ => py.1)
  have u := Nat.le_mul_of_pos_left (m*h^3) (by omega : 0 < early k (2*m))
  exact ⟨j,w,by omega⟩

-- Sum whole stages h+1 through h+r. The slack term charges every
-- representation with small right term, even if never selected.
theorem interval_cost (h m r : Nat) (lo : 4 ≤ h) (mh : 2*m ≤ h) (pos : 0<m)
    (ok : ∀ j ≤ h+r, HasPair (2*j+4)) :
    ∃ i, Here i (2*(h+r)+4) 2 ∧ r*(m*h^3) ≤ clock i + short h r (2*m)*(m*h^3) := by
  induction r with
  | zero =>
    obtain ⟨i,a,_⟩ := stage_start (h+1) (fun j lt => ok j (by omega))
    rw [show 2*(h+0)+4=2*(h+1)+2 by omega]
    exact ⟨i,a,by simp⟩
  | succ r ih =>
    obtain ⟨i,hi,z⟩ := ih (fun j le => ok j (by omega))
    rw [show 2*(h+r)+4=2*(h+(r+1))+2 by omega] at hi
    obtain ⟨j,hj,v⟩ := stage_cost _ h m lo (by omega) mh pos (ok (h+(r+1)) (by omega)) i hi
    unfold short at *
    rw [tally,Nat.succ_mul r (m*h^3),Nat.add_mul]
    exact ⟨j,hj,by omega⟩

theorem lower_general (h m e f k t : Nat) (lo : 4 ≤ h) (mh : 2*m ≤ h)
    (pe : 2^(2*e) ≤ 4*h+4) (pf : 2^(2*f) ≤ 2*m) (fit : 500*m ≤ e*f)
    (cover : 2*h < k) (mac : IntegerTape.Machine)
    (path : IntegerTape.run IntegerTape.seed t = some mac) (x : 2*(k:Int)+8 ≤ mac.head ∧ mac.head ≤ 2*(k:Int)+9) :
    m*h^4 ≤ 12*t := by
  have pos : 0 < m := by
    have e : 0 < 2^(2*f) := Nat.pow_pos (by decide)
    omega
  have ok := (threshold k _ x.1 x.2).mp ⟨t,mac,path,rfl⟩
  obtain ⟨i,⟨a,b⟩,w⟩ := interval_cost h m h lo mh pos (fun j hj => ok j (by omega))
  have l : (checkpoint i).time ≤ t := by
    by_cases lt : t < (checkpoint i).time
    · have := (footprint i _).mp ⟨t,lt,mac,path,rfl⟩
      omega
    omega
  have z := Nat.mul_le_mul_right (m*h^3) (sparse h m e f lo mh pe pf fit pos)
  rw [Nat.mul_assoc] at z
  rw [show m*h^4=h*(m*h^3) by grind]
  unfold clock at w
  omega

def scale (h : Nat) := h.log2/1000
def depth (h : Nat) := (scale h).log2/2
def penalty (h : Nat) := scale h * depth h

theorem scale_high (h : Nat) (pos : 0 < h) :
    2^(2*(500*scale h)) ≤ h := by
  rw [← Nat.le_log2 (by omega)]
  unfold scale
  omega

theorem depth_high (h : Nat) (pos : 0 < scale h) : 2^(2*depth h) ≤ scale h := by
  rw [← Nat.le_log2 (by omega)]
  unfold depth
  omega

theorem lower (k t : Nat) (lo : 9 ≤ k) (mac : IntegerTape.Machine)
    (path : IntegerTape.run IntegerTape.seed t = some mac) (x : 2*(k:Int)+8 ≤ mac.head ∧ mac.head ≤ 2*(k:Int)+9) :
    penalty ((k-1)/2) * ((k-1)/2)^4 ≤ 12*t := by
  let h := (k-1)/2
  change penalty h*h^4 ≤ _
  have base : 4 ≤ h := by unfold h; omega
  by_cases z : penalty h = 0
  · rw [z,Nat.zero_mul];omega
  have both := Nat.pos_of_ne_zero z
  unfold penalty at both
  have p := Nat.pos_of_mul_pos_right both
  have q := Nat.pos_of_mul_pos_left both
  have a := scale_high h (by omega)
  have b := depth_high h p
  have c : depth h ≤ scale h := by
    have := Nat.lt_two_pow_self (n:=2*depth h)
    omega
  have d : 2*penalty h ≤ h := by
    have step := Nat.le_of_lt (Nat.lt_two_pow_self (n:=scale h))
    have e := Nat.mul_le_mul step (Nat.le_trans c step)
    rw [← Nat.pow_add] at e
    apply Nat.le_trans (Nat.mul_le_mul_left 2 e)
    rw [Nat.mul_comm 2 _,← Nat.pow_succ]
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) a
  apply lower_general h (penalty h) (500*scale h) (depth h) k t base d
    (by omega) _ _ (by unfold h; omega) mac path x
  · exact Nat.le_trans b (Nat.le_trans (Nat.le_mul_of_pos_right _ q) (by unfold penalty; omega))
  · unfold penalty; rw [Nat.mul_assoc]; exact Nat.le_refl _


-- If the machine passes arbitrarily many stages, no quartic-rate
-- schedule suffices to reach the corresponding cells on time.
theorem superquartic (c : Nat) :
    ∃ k₀ : Nat, ∀ k : Nat, k₀ ≤ k → ∀ t mac, IntegerTape.run IntegerTape.seed t = some mac →
      2*(k:Int)+8 ≤ mac.head ∧ mac.head ≤ 2*(k:Int)+9 → c*(2*k+4)^4 < t := by
  let a := 12*(c+1)*6^4
  let b := 2^(1000*a)
  refine ⟨2*b+10, ?_⟩
  intro k hk t mac path x
  let h := (k-1)/2
  have lh : 4 ≤ h := by unfold h; omega
  have hb : b ≤ h := by unfold h; omega
  have lg : 1000*a ≤ h.log2 := (Nat.le_log2 (by omega)).mpr hb
  have big : a ≤ scale h := by unfold scale; omega
  have db : 2 ≤ (scale h).log2 := by
    apply (Nat.le_log2 _).mpr
    · unfold a at big; omega
    · unfold a at big; omega
  have dh : a ≤ penalty h :=
    Nat.le_trans big (Nat.le_mul_of_pos_right _ (by unfold depth; omega))
  have l : penalty h * h^4 ≤ 12*t := lower k t (by omega) mac path x
  have z := Nat.mul_le_mul_right (h^4) dh
  have ratio : 2*k+4 ≤ 6*h := by unfold h; omega
  have lift := Nat.mul_le_mul_left (c+1) (Nat.pow_le_pow_left ratio 4)
  have strict := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self c)
      (Nat.pow_pos (by omega) : 0 < (2*k+4)^4)
  change c*(2*k+4)^4 < (c+1)*(2*k+4)^4 at strict
  rw [Nat.mul_pow,← Nat.mul_assoc] at lift
  unfold a at z
  rw [Nat.mul_assoc 12,Nat.mul_assoc 12] at z
  omega

theorem no_quartic (c : Nat)
    (quick : ∀ k, ∃ t ≤ c*(2*k+4)^4, ∃ mac,
      IntegerTape.run IntegerTape.seed t = some mac ∧ mac.head=2*(k:Int)+8) :
    False := by
  obtain ⟨k,h⟩ := superquartic c
  obtain ⟨t,l,mac,path,x⟩ := quick k
  have := h k (Nat.le_refl k) t mac path ⟨by omega,by omega⟩
  omega

theorem left_limit (t : Nat) (j : Int) (visit : Scanned t j) : -2 ≤ j := by
  obtain ⟨u,lt,m,p,x⟩ := visit
  rcases stages t with ⟨g,_⟩| ⟨k,_,_,_,v⟩
  · obtain ⟨i,_,a,_⟩ := stage_start (t+1) (fun j hj => g j (by omega))
    unfold clock floorTime at a
    exact ((footprint i j).mp ⟨u,by omega,m,p,x⟩).1
  exact ((failed_range _ v _).mp ⟨u,m,p,x⟩).1

-- A statement for all times, not just successful checkpoints. It applies
-- without a Goldbach assumption, even if the machine becomes periodic.
theorem subroot (c : Nat) :
    ∃ T : Nat, ∀ t : Nat, T ≤ t → ∀ j : Int, Scanned t j → c*j.natAbs^4 < t := by
  obtain ⟨k₀,g⟩ := superquartic (16*c)
  refine ⟨c*(2*k₀+12)^4+1,?_⟩
  intro t ht j hj
  have l := left_limit t j hj
  by_cases small : j.natAbs ≤ 2*k₀+12
  · have r := Nat.mul_le_mul_left c (Nat.pow_le_pow_left small 4)
    omega
  let k := (j.toNat-8)/2
  obtain ⟨u,lt,m,p,x⟩ := hj
  have a : k₀ ≤ k := by unfold k; omega
  have e : 2*(k:Int)+8 ≤ m.head ∧ m.head ≤ 2*(k:Int)+9 := by unfold k; omega
  have v := g k a u m p e
  have r := Nat.mul_le_mul_left c
    (Nat.pow_le_pow_left (by omega : j.natAbs ≤ 2*(2*k+4)) 4)
  rw [Nat.mul_pow,← Nat.mul_assoc, Nat.mul_comm c (2^4)] at r
  exact Nat.lt_of_le_of_lt r (Nat.lt_trans v lt)

#print axioms count_bound
#print axioms lower
#print axioms superquartic
#print axioms subroot
end
end GoldbachBounce.Density
