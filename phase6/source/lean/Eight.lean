import Signature

/- Literal edges, arbitrary guesses, cycles and shared intermediate states.
   Repeated tests are allowed inside each piece. -/
namespace Phase6B.Eight
open Classical Phase6B.Semantic Phase6B.Triangle Phase6B.Wring
open Phase6B.Margin Phase6B.Frequency Phase6B.Mix Phase6B.Signature
noncomputable section

variable {Q I : Type}

structure Graph (I Q : Type) where
  start : Q
  finish : Q
  free : Q → Q → Prop
  edge : Q → I → Bool → Q → Prop

inductive Walk (G : Graph I Q) (x : Word I) : Q → Word I → Q → Prop
  | stop (a) : Walk G x a (fun _ => false) a
  | free {a b c s} : G.free a b → Walk G x b s c → Walk G x a s c
  | test {a b c s i} : G.edge a i (x i) b → Walk G x b s c →
       Walk G x a (fun j => decide (j=i) || s j) c

def Reliable (G : Graph I Q) (F : Word I → Prop) :=
  ∀ x s, Walk G x G.start s G.finish → F x

variable {G : Graph I Q} {F : Word I → Prop} {a b c : Q} {x y : Word I} {u v : Word I}

theorem exchange (w : Walk G x a u b) (agree : ∀ i, u i=true → y i=x i) :
    Walk G y a u b := by
  induction w with
  | stop => exact .stop _
  | free h _ ih => exact .free h (ih agree)
  | @test a b c s i h _ ih =>
    have e : y i=x i := agree i (by simp)
    apply Walk.test (i:=i) _ (ih (fun j hj => agree j (by simp [hj])))
    rwa [e]

theorem link (w : Walk G x a u b) (w' : Walk G x b v c) :
    ∃ r, Walk G x a r c := by
  induction w with
  | stop => exact ⟨_,w'⟩
  | free h _ ih =>
    obtain ⟨r,wr⟩ := ih w'
    exact ⟨_,.free h wr⟩
  | test h _ ih =>
    obtain ⟨r,wr⟩ := ih w'
    exact ⟨_,.test h wr⟩

abbrev Part := Fin 8
abbrev Slot := Fin 9
abbrev Cut := Part → Bool
abbrev Stops (Q : Type) := Slot → Q
abbrev Paint (I : Type) := I → Part

def cost (z : Rates) (t : Cut) : Nat :=
  (if t 0 then z.g else 0)+(if t 1 then z.q-z.g else 0)+
  (if t 2 then z.g else 0)+(if t 3 then z.q-z.g else 0)+
  (if t 4 then z.g else 0)+(if t 5 then z.q-z.g else 0)+
  (if t 6 then z.g else 0)+(if t 7 then z.q-z.g else 0)

def owns (paint : Paint I) (t : Cut) : Word I := fun i => t (paint i)
def zone (paint : Word I → Paint I) (t : Cut) : Support I :=
  fun x => owns (paint x) t

structure Setup (G : Graph I Q) (ls : List I) (z : Rates)
    (x : Word I) (q : Stops Q) (p : Paint I) : Prop where
  ini : q 0 = G.start
  fin : q 8 = G.finish
  part : ∀ i : Part, Walk G x (q i.castSucc) (fun j => decide (p j=i)) (q i.succ)
  count : ∀ t : Cut, (supp ls (owns p t)).length ≤ cost z t

def Scheduled (G : Graph I Q) (ls : List I) (z : Rates) (x : Word I) :=
  ∃ (q : Stops Q) (p : Paint I), Setup G ls z x q p

theorem all_steps (q : Stops Q) (x : Word I)
    (h : ∀ i : Part, ∃ r, Walk G x (q i.castSucc) r (q i.succ)) :
    ∃ r, Walk G x (q 0) r (q 8) := by
  have aux : ∀ n (hn : n<9), ∃ r, Walk G x (q 0) r (q ⟨n,hn⟩) := by
    intro n
    induction n with
    | zero => intro _; exact ⟨_,.stop _⟩
    | succ n ih =>
      intro hn
      obtain ⟨u,hu⟩ := ih (by omega)
      obtain ⟨v,hv⟩ := h ⟨n, by omega⟩
      exact link hu hv
  exact aux 8 (by decide)

variable {ls : List I} {z : Rates} {xs : List (Word I)}
         {q : Stops Q} {p : Word I → Paint I}

theorem all_mix (re : Reliable G F) (s : ∀ x ∈ xs, Setup G ls z x q (p x))
    (t : Cut) : Mixes F xs (zone p t) := by
  intro x mx y my w ax ay
  have xx := s x mx
  have yy := s y my
  have steps : ∀ i : Part, ∃ r, Walk G w (q i.castSucc) r (q i.succ) := by
    intro i
    cases h : t i with
    | false =>
      refine ⟨_,exchange (yy.part i) ?_⟩
      intro j hj
      apply ay
      change t (p y j)=false
      rw [of_decide_eq_true hj,h]
    | true =>
      refine ⟨_,exchange (xx.part i) ?_⟩
      intro j hj
      apply ax
      change t (p x j)=true
      rw [of_decide_eq_true hj,h]
  obtain ⟨r,hr⟩ := all_steps q w steps
  rw [xx.ini,xx.fin] at hr
  exact re w r hr

theorem piece (re : Reliable G F) (s : ∀ x ∈ xs, Setup G ls z x q (p x))
    (t : Cut) {k : Nat} (bound : cost z t≤k) : Piece ls F xs (zone p t) k :=
  ⟨all_mix re s t,fun x h => Nat.le_trans ((s x h).count t) bound⟩

def lessCut (t u : Cut) := ∀ i, t i=true → u i=true
def gap (u t : Cut) : Cut := fun i => u i && !t i
def opposite (u : Cut) : Cut := fun i => !u i

theorem trim (s : ∀ x ∈ xs, Setup G ls z x q (p x)) (u t : Cut)
    (inc : lessCut t u) (small : cost z (gap u t) ≤ z.g) :
    Trim ls xs (zone p u) (zone p t) z.g := by
  intro x hx
  exact ⟨fun i => inc (p x i), Nat.le_trans ((s x hx).count (gap u t)) small⟩

def introSplit (re : Reliable G F) (s : ∀ x ∈ xs, Setup G ls z x q (p x))
    (u t v : Cut) (lt : cost z t≤z.h) (lv : cost z v≤z.h)
    (it : lessCut t u) (iv : lessCut v (opposite u))
    (st : cost z (gap u t)≤z.g) (sv : cost z (gap (opposite u) v)≤z.g) :
    Split ls F xs z (zone p u) :=
  ⟨zone p t,zone p v,piece re s t lt,piece re s v lv,trim s u t it st,
   trim s (opposite u) v iv sv⟩

def mark (js : List Nat) : Cut := fun i => decide (i.val ∈ js)
def join (u v : Cut) : Cut := fun i => u i || v i
def apartCut (u v : Cut) := ∀ i, u i=true → v i≠true

theorem zones_apart (xs : List (Word I)) (p : Word I → Paint I)
    (u v : Cut) (h : apartCut u v) : apart xs (zone p u) (zone p v) :=
  fun x _ i => h (p x i)

def qa := mark [0,1]
def qb := mark [2,3]
def qc := mark [4,5]

@[simp] private theorem val3 : (3 : Part).val = 3 := rfl
@[simp] private theorem val4 : (4 : Part).val = 4 := rfl
@[simp] private theorem val5 : (5 : Part).val = 5 := rfl
@[simp] private theorem val6 : (6 : Part).val = 6 := rfl
@[simp] private theorem val7 : (7 : Part).val = 7 := rfl

def make_data (re : Reliable G F) (s : ∀ x ∈ xs, Setup G ls z x q (p x))
    (sz : z.g ≤ z.q) (hs : 2*z.q-z.g ≤ z.h) : Data ls F xs z := by
  refine ⟨zone p qa,zone p qb,zone p qc,piece re s qa ?_,piece re s qb ?_,
    zones_apart xs p qa qb (by unfold apartCut; decide),
    zones_apart xs p qa qc (by unfold apartCut; decide),
    zones_apart xs p qb qc (by unfold apartCut; decide),?_,?_,?_⟩
  · simp [cost,qa,mark]; omega
  · simp [cost,qb,mark]; omega
  · apply introSplit re s (join qa qb) (mark [1,2,3]) (mark [5,6,7])
    all_goals first | unfold lessCut; decide | simp [cost,qa,qb,join,mark,gap,opposite] <;> omega
  · apply introSplit re s (join qa qc) (mark [1,4,5]) (mark [3,6,7])
    all_goals first | unfold lessCut; decide | simp [cost,qa,qc,join,mark,gap,opposite] <;> omega
  · apply introSplit re s (join qb qc) (mark [3,4,5]) (mark [1,6,7])
    all_goals first | unfold lessCut; decide | simp [cost,qb,qc,join,mark,gap,opposite] <;> omega

#print axioms exchange
#print axioms all_mix
#print axioms make_data

def logs (states : List Q) : Nat → List (List Q)
  | 0 => [[]]
  | n+1 => states.flatMap (fun a => (logs states n).map (a::·))

theorem logs_len (states : List Q) (n : Nat) : (logs states n).length=states.length^n := by
  induction n with
  | zero => simp [logs]
  | succ n ih =>
    rw [logs,block_len states _ (states.length^n) (fun a _ => by rw [List.length_map,ih]),
        Nat.pow_succ,Nat.mul_comm]

theorem logs_mem (states : List Q) (h : ∀ i, i∈states) (qs : List Q) (n : Nat)
    (k : qs.length=n) : qs ∈ logs states n := by
  induction qs generalizing n with
  | nil => subst n; exact List.mem_cons_self
  | cons a qs ih =>
    subst n
    rw [List.length_cons,logs]
    exact List.mem_flatMap.mpr ⟨a,h _,List.mem_map.mpr ⟨qs,ih _ rfl,rfl⟩⟩

def record (q : Stops Q) := [q 1,q 2,q 3,q 4,q 5,q 6,q 7]

theorem record_eq {q q' : Stops Q} (h0 : q 0=q' 0) (h8 : q 8=q' 8)
    (e : record q=record q') : q=q' := by
  simp only [record,List.cons.injEq,and_true] at e
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := e
  funext i
  have cases9 : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 := by
    revert i
    decide
  rcases cases9 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

theorem one_record [DecidableEq I] (nd : ls.Nodup) (full : ∀ i, i ∈ ls)
    (nx : xs.Nodup) (se : Sensitive F) (rf : RectFree F z.r)
    (h : Arithmetic z ls.length) (sz : z.g ≤ z.q) (hs : 2*z.q-z.g ≤ z.h)
    (re : Reliable G F) (code : List Q)
    (each : ∀ x ∈ xs, ∃ (q : Stops Q) (p : Paint I),
      Setup G ls z x q p ∧ record q=code) :
    xs.length ≤ 8*z.s + 4096^z.t*z.m := by
  cases xs with
  | nil => exact Nat.zero_le _
  | cons x xs =>
    let rows := x::xs
    obtain ⟨q0,p0,h0,v0⟩ := each x List.mem_cons_self
    have pick : ∀ y, ∃ p : Paint I, y∈rows → Setup G ls z y q0 p := by
      intro y
      by_cases m : y∈rows
      · obtain ⟨q1,p1,h1,v1⟩ := each y m
        have e := record_eq (h1.ini.trans h0.ini.symm) (h1.fin.trans h0.fin.symm)
          (v1.trans v0.symm)
        subst q1
        exact ⟨p1,fun _ => h1⟩
      · exact ⟨p0,fun r => False.elim (m r)⟩
    let paint := fun y => Classical.choose (pick y)
    have joint : ∀ y∈rows, Setup G ls z y q0 (paint y) :=
      fun y => Classical.choose_spec (pick y)
    exact Nat.le_of_lt (eight_bound nd full nx se rf h (make_data re joint sz hs))

/- No width, determinism or time bound is needed off the chosen walks. -/
theorem scheduled_bound [DecidableEq I] (nd : ls.Nodup) (full : ∀ i, i ∈ ls)
    (nx : xs.Nodup) (se : Sensitive F) (rf : RectFree F z.r)
    (h : Arithmetic z ls.length) (sz : z.g ≤ z.q) (hs : 2*z.q-z.g ≤ z.h)
    (re : Reliable G F) (states : List Q) (pool : ∀ q, q ∈ states)
    (each : ∀ x ∈ xs, Scheduled G ls z x) :
    xs.length ≤ states.length^7 * (8*z.s + 4096^z.t*z.m) := by
  let ok := fun (code : List Q) x => ∃ (q : Stops Q) (p : Paint I),
      Setup G ls z x q p ∧ record q=code
  rw [← logs_len]
  apply cover_len xs (logs states 7) ok
  · intro x hx
    obtain ⟨q,p,hx⟩ := each x hx
    exact ⟨record q,logs_mem states pool _ 7 rfl,q,p,hx,rfl⟩
  · intro code _
    apply one_record nd full (sel_nd nx _) se rf h sz hs re code
    exact fun _ hm => (sel_mem.mp hm).2

#print axioms one_record
#print axioms scheduled_bound

end
end Phase6B.Eight
