import Std
/- Two separate barriers. Integer mass units. Any rational table can be
scaled. No empirical, stability or independence assumptions are inferred.
f2: exact projection of the monotone coupling.
ordered: whole chain criterion for an arbitrary finite list of boxes.
f3: adds the common cells C,R and the good population cap. -/
namespace Gates
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

-- The cells in a row are the masses of the four responding types
-- with (explanation, opportunity) barriers ordered 00,10,01,11.
structure Types where
  a : Int
  b : Int
  c : Int
  j : Int

def Types.valid (p : Types) :=
  0 ≤ p.a ∧ 0 ≤ p.b ∧ 0 ≤ p.c ∧ 0 ≤ p.j
def Types.total (p : Types) := p.a+p.b+p.c+p.j
def Types.diff (p : Types) := p.c-p.b

def stable (p q : Types) :=
  ∃ x y : Int, 0 ≤ x ∧ 0 ≤ y ∧
    p.a=q.a+x ∧ p.b=q.b+y ∧ q.c=p.c+x ∧ q.j=p.j+y

theorem f1 (p q : Types) :
    stable p q ↔
    (p.total=q.total ∧ p.a+p.c=q.a+q.c ∧ q.a≤p.a ∧ q.b≤p.b) := by
  unfold stable Types.total
  constructor
  · rintro ⟨x,y,h⟩
    omega
  · intro h
    exact ⟨p.a-q.a,p.b-q.b,by omega⟩

theorem signed (p q : Types) (h : stable p q) :
    0 ≤ q.j-p.j ∧ q.j-p.j ≤ q.diff-p.diff ∧
    q.diff-p.diff = (p.a-q.a)+(p.b-q.b) := by
  rcases h with ⟨x,y,h⟩
  unfold Types.diff
  omega

-- x = 00 -> 10, y = 01 -> 11, z = 00 -> 01,
-- d = 00 -> 11, e = 10 -> 11, v,w are 10 and 01 stayers.
def flow (p q : Types) (W : Int) :=
  ∃ x y z d e v w : Int,
    0≤x ∧ 0≤y ∧ 0≤z ∧ 0≤d ∧ 0≤e ∧ 0≤v ∧ 0≤w ∧
    p.a=q.a+x+z+d ∧ p.b=v+e ∧ p.c=w+y ∧
    q.b=v+x ∧ q.c=w+z ∧ q.j=p.j+y+d+e ∧ W=x+y

theorem f2 (p q : Types) (hp : p.valid) (hq : q.valid)
    (r : p.total=q.total) (W : Int) :
    flow p q W ↔
     max 0 (q.b-p.b) + max 0 (p.c-q.c) ≤ W ∧
     W ≤ min (p.a-q.a-(q.c-p.c)) (q.b+p.c) := by
  unfold Types.valid at hp hq
  unfold Types.total at r
  constructor
  · rintro ⟨x,y,z,d,e,v,w,h⟩
    omega
  · intro h
    let x := max (max 0 (q.b-p.b)) (W-p.c)
    let y := W-x
    exact ⟨x,y,q.c-p.c+y,p.a-q.a-(q.c-p.c)-W,p.b-q.b+x,q.b-x,p.c-y,
        by unfold y x; omega⟩

-- Each interval has already been adjusted for contamination. The two
-- coordinates are good A and good T=A+B. The recursion keeps thresholds
-- for individual A, individual B and their sum.
structure Box where
  al : Int
  au : Int
  tl : Int
  tu : Int

structure Need where
  a : Int
  b : Int
  t : Int

def meets (w : Need) (a b : Int) :=
  w.a ≤ a ∧ w.b ≤ b ∧ w.t ≤ a+b

def update (x : Box) (w : Need) : Need :=
  let a := max x.al w.a
  let d := max x.tl w.t
  let b := max w.b (d-x.au)
  ⟨a,b,max d (a+b)⟩

def localOK (x : Box) (w : Need) :=
  (update x w).a ≤ x.au ∧ (update x w).t ≤ x.tu

def choose (x : Box) (a b u v : Int) :=
  (u≤a ∧ v≤b ∧ x.al≤u ∧ u≤x.au ∧ x.tl≤u+v ∧ u+v≤x.tu)

theorem step (x : Box) (w : Need) (a b : Int) :
    (∃ u v, choose x a b u v ∧ meets w u v) ↔
    localOK x w ∧ meets (update x w) a b := by
  constructor
  · rintro ⟨u,v,h,k⟩
    simp only [localOK,meets,choose,update] at *
    omega
  · intro h
    let t := (update x w).t
    let u := min (min a x.au) (t-(update x w).b)
    refine ⟨u,t-u,?_⟩
    simp only [u,t,localOK,meets,choose,update] at *
    omega

def req : List Box → Need
  | [] => ⟨0,0,0⟩
  | x::xs => update x (req xs)

def checkRows : List Box → Prop
  | [] => True
  | x::xs => localOK x (req xs) ∧ checkRows xs

def fits : List Box → Int → Int → Prop
  | [], a, b => 0≤a ∧ 0≤b
  | x::xs, a, b => ∃ u v, choose x a b u v ∧ fits xs u v

theorem ordered (xs : List Box) (a b : Int) :
    fits xs a b ↔ checkRows xs ∧ meets (req xs) a b := by
  induction xs generalizing a b with
  | nil =>
    simp only [fits,checkRows,req,meets,true_and]
    omega
  | cons x xs ih =>
    rw [fits,checkRows,req]
    constructor
    · rintro ⟨u,v,h,j⟩
      obtain ⟨ok,y⟩ := (ih u v).mp j
      obtain ⟨okx,k⟩ := (step x (req xs) a b).mp ⟨u,v,h,y⟩
      exact ⟨⟨okx,ok⟩,k⟩
    · rintro ⟨⟨okx,ok⟩,k⟩
      obtain ⟨u,v,h,j⟩ := (step x (req xs) a b).mpr ⟨okx,k⟩
      exact ⟨u,v,h,(ih u v).mpr ⟨ok,j⟩⟩

-- cl,cu and rl,ru are the intersection bounds for the common cells,
-- g bounds total good mass. The base case of fits gives nonnegativity.
theorem f3 (xs : List Box) (cl cu rl ru g : Int) :
    (∃ c r, cl≤c ∧ c≤cu ∧ rl≤r ∧ r≤ru ∧ r≤g ∧ fits xs c (r-c)) ↔
    checkRows xs ∧
    max cl (req xs).a ≤ cu ∧
    max (max rl (req xs).t) (max cl (req xs).a + (req xs).b) ≤ min ru g := by
  constructor
  · rintro ⟨c,r,h1,h2,h3,h4,h5,h⟩
    obtain ⟨ok,k⟩ := (ordered xs _ _).mp h
    refine ⟨ok,?_⟩
    unfold meets at k
    omega
  · rintro ⟨ok,h⟩
    let c := max cl (req xs).a
    let r := max (max rl (req xs).t) (c + (req xs).b)
    refine ⟨c,r,?_,?_,?_,?_,?_,(ordered xs _ _).mpr ⟨ok,?_⟩⟩
    all_goals simp only [r,c,meets] at * <;> omega

-- Equivalent implementation storing (alpha,beta,lambda) instead of
-- (alpha,beta,max lambda (alpha+beta)). An infeasible A cap is
-- already a rejection, so only prefixes satisfying the cap must agree.
def normalize (z : Need) : Need := ⟨z.a,z.b,max z.t (z.a+z.b)⟩
def rawUpdate (x : Box) (z : Need) : Need :=
  let a := max x.al z.a
  let d := max x.tl z.t
  let b := max z.b (d-x.au)
  ⟨a,b,d⟩
theorem normalize_eq (x : Box) (z : Need)
    (h : (rawUpdate x z).a ≤ x.au) :
    normalize (rawUpdate x z) = update x (normalize z) := by
  simp only [rawUpdate,normalize,update,Need.mk.injEq] at *
  exact ⟨trivial,by omega,by omega⟩

def raw : List Box → Need
  | [] => ⟨0,0,0⟩
  | x::xs => rawUpdate x (raw xs)

def testRaw : List Box → Prop
  | [] => True
  | x::xs => (raw (x::xs)).a ≤ x.au ∧ (normalize (raw (x::xs))).t ≤ x.tu ∧ testRaw xs

theorem sameScan (xs : List Box) :
    (testRaw xs ↔ checkRows xs) ∧ (testRaw xs → normalize (raw xs) = req xs) := by
  induction xs with
  | nil => exact ⟨Iff.rfl,fun _ => rfl⟩
  | cons x xs ih =>
    have base (u : testRaw xs) (v : (raw (x::xs)).a ≤ x.au) :
        normalize (raw (x::xs)) = req (x::xs) := by
      rw [req,← ih.2 u]
      exact normalize_eq x _ v
    constructor
    · constructor
      · rintro ⟨a,t,h⟩
        have e := base h a
        exact ⟨⟨by change (req (x::xs)).a ≤ _; rw [← e]; exact a,
          by change (req (x::xs)).t ≤ _; rw [← e]; exact t⟩, ih.1.mp h⟩
      · rintro ⟨⟨a,t⟩,h⟩
        have u := ih.1.mpr h
        rw [← ih.2 u] at a
        have v : (raw (x::xs)).a ≤ x.au := a
        exact ⟨v,by rw [base u v]; exact t,u⟩
    · rintro ⟨a,_,h⟩
      exact base h a

#print axioms sameScan
#print axioms f1
#print axioms signed
#print axioms f2
#print axioms ordered
#print axioms f3
end Gates
