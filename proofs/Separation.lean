import Std
/- No packages beyond Lean 4.19.  Integer units and arbitrary scale g.
The interpretation for real perturbations is by exact rational rescaling and
continuity, as detailed in 03_blocks.md.  No analytic result is imported.
-/
namespace Revision
set_option maxHeartbeats 4000000

def clamp (w x : Int) := max 0 (min w x)

theorem gap_formula (w v q : Int) (hw : w ≥ 0) (hq : q ≥ 0) :
  clamp w (v+q) - clamp w v =
    min (w-clamp w v) (max 0 (q-max 0 (-v))) := by
  unfold clamp
  omega

theorem cap_eq (h l x y : Int) (hh : h > 0) :
    (∀ e : Int, 0 ≤ e → min h (max 0 (x+e-l)) = min h (max 0 (y+e-l))) ↔
    min (h+l) x = min (h+l) y := by
  constructor
  · intro eq
    have h0 := eq 0 (by omega)
    have h1 := eq (max 0 (l - min x y)) (by omega)
    omega
  · intro he e h
    omega

theorem step_keeps (k a b u v e : Int) (ha : k ≤ a) (hb : k ≤ b)
    (he : 0 ≤ e) (h : min k u = min k v) :
    min k (min a (u+e)) = min k (min b (v+e)) := by
  omega

theorem step_collapses (k u v e : Int) (he : 0 ≤ e) (h : min k u = min k v) :
    min k (u+e) = min k (v+e) := by
  omega

/-- One pair of baseline states and a common one-sided shock. -/
structure Row where
  a : Int
  b : Int
  e : Nat

def high (w : Int) (r : Row) : Row := ⟨w-r.a,w-r.b,r.e⟩

def sim (w : Int) : List Row → Int → Int → Int × Int
  | [], u, v => (u,v)
  | r::t, u, v => sim w t (min (w-r.a) (u+r.e)) (min (w-r.b) (v+r.e))

def safe (w k : Int) (r : Row) : Prop :=
  0 ≤ r.a ∧ 0 ≤ r.b ∧ k ≤ w-r.a ∧ k ≤ w-r.b

theorem pre (w k : Int) (t : List Row)
    (hs : ∀ r ∈ t, safe w k r) (u v : Int) (h : min k u = min k v) :
    min k (sim w t u v).1 = min k (sim w t u v).2 := by
  induction t generalizing u v with
  | nil => exact h
  | cons r t ih =>
    have ha := hs r (by simp)
    exact ih (fun z hz => hs z (by simp [hz])) _ _
      (step_keeps k (w-r.a) (w-r.b) u v r.e ha.2.2.1 ha.2.2.2 (by omega) h)

theorem sim_append (w : Int) (f g : List Row) (u v : Int) :
  sim w (f++g) u v = sim w g (sim w f u v).1 (sim w f u v).2 := by
  induction f generalizing u v with
  | nil => rfl
  | cons a f ih => exact ih _ _

theorem afterEq (w : Int) (t : List Row)
    (ht : ∀ r ∈ t, r.a = r.b) (u : Int) : (sim w t u u).1 = (sim w t u u).2 := by
  induction t generalizing u with
  | nil => rfl
  | cons r t ih =>
    have h := ht r (by simp)
    simp only [sim,h]
    exact ih (fun z hz => ht z (by simp [hz])) _

theorem guard (w k : Int) (f : List Row) (r : Row) (t : List Row)
    (hs : ∀ z ∈ f, safe w k z) (ha : w-r.a=k) (hb : w-r.b=k)
    (ht : ∀ z ∈ t, z.a=z.b) :
    (sim w (f++r::t) 0 0).1 = (sim w (f++r::t) 0 0).2 := by
  have h := pre w k f hs 0 0 rfl
  have m := step_collapses k _ _ r.e (by omega) h
  rw [sim_append]
  simp only [sim,ha,hb,m]
  exact afterEq w t ht _

/-- Replay increments reconstructed as differences of the two stored baselines. -/
def actual (w : Int) : List Row → Int → Int → Int → Int → Int × Int
  | [], _, _, x, y => (x,y)
  | r::t, a, b, x, y =>
    actual w t r.a r.b (clamp w (x+(r.a-a)+r.e)) (clamp w (y+(r.b-b)+r.e))

theorem to_actual (w : Int) (t : List Row) (hs : ∀ r ∈ t, safe w 0 r)
    (a b u v : Int) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    let zs := actual w t a b (a+u) (b+v)
    let q := sim w t u v
    zs = ((t.getLast?.map Row.a).getD a + q.1, (t.getLast?.map Row.b).getD b + q.2) := by
  induction t generalizing a b u v with
  | nil => rfl
  | cons r t ih =>
    have hu' := hs r (by simp)
    unfold safe at hu'
    have er : clamp w (a+u+(r.a-a)+r.e) = r.a + min (w-r.a) (u+r.e) := by
      unfold clamp
      omega
    have es : clamp w (b+v+(r.b-b)+r.e) = r.b + min (w-r.b) (v+r.e) := by
      unfold clamp
      omega
    simp only [actual,sim,er,es]
    have f := ih (fun z hz => hs z (by simp [hz])) r.a r.b
          (min (w-r.a) (u+r.e)) (min (w-r.b) (v+r.e)) (by omega) (by omega)
    cases t <;> exact f

end Revision

namespace Revision
set_option maxHeartbeats 4000000

structure PairBlock where
  left : Bool  -- true means P
  right : Bool
  e : Fin 7 → Nat

def panel (x g : Int) (s : PairBlock) : List Row :=
  [⟨x-4*g,x-4*g,s.e 0⟩,⟨x-g,x-g,s.e 1⟩,⟨x+2*g,x+2*g,s.e 2⟩,
   ⟨if s.left then x+5*g else x-2*g,if s.right then x+5*g else x-2*g,s.e 3⟩,
   ⟨x+g,x+g,s.e 4⟩,⟨x+4*g,x+4*g,s.e 5⟩,⟨x,x,s.e 6⟩]

def panels (x g : Int) (s : List PairBlock) := s.flatMap (panel x g)

theorem bounds (x g : Int) (hg : 0 < g) (s : List PairBlock) :
    ∀ r ∈ panels x g s, x-4*g ≤ r.a ∧ r.a ≤ x+5*g ∧ x-4*g ≤ r.b ∧ r.b ≤ x+5*g := by
  intro r hr
  obtain ⟨b,_,h⟩ := List.mem_flatMap.mp hr
  simp only [panel,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h <;> subst r <;> simp only <;> (repeat split)
  all_goals omega

theorem final_guard (w k : Int) (f : List Row) (r : Row) (t : List Row)
    (hs : ∀ z ∈ f, safe w k z) (ha : w-r.a=k) (hb : w-r.b=k)
    (ht : ∀ z ∈ t, z.a=z.b) (hk : 0 ≤ k)
    (hrest : ∀ z ∈ r::t, safe w 0 z)
    (a : Int) (last : ((f++r::t).getLast?.map Row.a).getD a =
      ((f++r::t).getLast?.map Row.b).getD a) :
    let zs := actual w (f++r::t) a a a a
    zs.1 = zs.2 := by
  have hp : ∀ z ∈ f++r::t, safe w 0 z := by
    intro z hz
    rcases List.mem_append.mp hz with h|h
    · have u := hs z h
      unfold safe at *
      omega
    · exact hrest z h
  have hh := to_actual w (f++r::t) hp a a 0 0 (by omega) (by omega)
  have gg := guard w k f r t hs ha hb ht
  simp only [Int.add_zero] at hh
  simp only [hh,gg,last]

theorem R7_up (w x g : Int) (hg : 0 < g) (hx : 4*g ≤ x) (hw : x ≤ w-5*g)
    (s : List PairBlock) (e : Fin 7 → Nat) :
    let rows := panels x g s ++ panel x g ⟨true,true,e⟩
    (actual w rows x x x x).1 = (actual w rows x x x x).2 := by
  let f : List Row := panels x g s ++ [⟨x-4*g,x-4*g,e 0⟩,⟨x-g,x-g,e 1⟩,⟨x+2*g,x+2*g,e 2⟩]
  let t : List Row := [⟨x+g,x+g,e 4⟩,⟨x+4*g,x+4*g,e 5⟩,⟨x,x,e 6⟩]
  let r : Row := ⟨x+5*g,x+5*g,e 3⟩
  have h := final_guard w (w-(x+5*g)) f r t
  have q : ∀ z ∈ f, safe w (w-(x+5*g)) z := by
    intro z hz
    rcases List.mem_append.mp hz with hf|hf
    · have hh := bounds x g hg s z hf
      unfold safe
      omega
    · simp at hf
      rcases hf with h|h|h <;> subst z <;> simp [safe] <;> omega
  have u := h q rfl rfl (by simp [t]) (by omega)
    (by intro z hz; simp [r,t] at hz; rcases hz with h|h|h|h <;> subst z <;> simp [safe] <;> omega)
    x (by simp [f,r,t])
  simpa [f,t,r,panel] using u

theorem R7_down_reflected (w x g : Int) (hg : 0 < g) (hx : 4*g ≤ x) (hw : x ≤ w-5*g)
    (s : List PairBlock) (e : Fin 7 → Nat) :
    let rows := (panels x g s ++ panel x g ⟨true,true,e⟩).map (high w)
    (actual w rows (w-x) (w-x) (w-x) (w-x)).1 =
    (actual w rows (w-x) (w-x) (w-x) (w-x)).2 := by
  let f := (panels x g s).map (high w)
  let r := high w ⟨x-4*g,x-4*g,e 0⟩
  let t := ((panel x g ⟨true,true,e⟩).drop 1).map (high w)
  have q : ∀ z ∈ f, safe w (x-4*g) z := by
    intro z hz
    obtain ⟨b,hb,he⟩ := List.mem_map.mp hz
    have hh := bounds x g hg s b hb
    subst z
    simp [safe,high]
    omega
  have u := final_guard w (x-4*g) f r t q (by simp [r,high]; omega) (by simp [r,high]; omega)
    (by simp [t,panel,high]) (by omega)
    (by intro z hz; simp [r,t,high,panel] at hz; rcases hz with h|h|h|h|h|h|h <;> subst z <;> simp [safe] <;> omega)
    (w-x) (by simp [f,r,t,panel,high])
  simpa [f,t,r,panel] using u

theorem reflect (x w : Int) (hw : 0 ≤ w) :
  w - clamp w x = clamp w (w-x) := by
  unfold clamp
  omega
end Revision

namespace Revision
set_option maxHeartbeats 4000000

def play (w : Int) : List Int → Int → Int
  | [], x => x
  | d::t, x => play w t (clamp w (x+d))

def block (g : Int) (p : Bool) : List Int :=
  [-4*g,3*g,3*g] ++ (if p then [3*g,-4*g] else [-4*g,3*g]) ++ [3*g,-4*g]

def edited (g : Int) (p : Bool) : List Int :=
  [0,3*g,3*g] ++ (if p then [3*g,-4*g] else [-4*g,3*g]) ++ [0,-4*g]

theorem uneditedForm (w g x : Int) (hg : 0 < g) (hw : 9*g ≤ w)
    (hx : 0 ≤ x) (hx' : x ≤ w) (p : Bool) :
    play w (block g p) x = min (if p then w-5*g else w-4*g) (max (4*g) x) := by
  cases p <;> simp [play,block,clamp] <;> omega

theorem editedForm (w g x : Int) (hg : 0 < g) (hw : 9*g ≤ w)
    (hx : 0 ≤ x) (hx' : x ≤ w) (p : Bool) :
    play w (edited g p) x = min (if p then w-8*g else w-5*g) (x+g) := by
  cases p <;> simp [play,edited,clamp] <;> omega

theorem fixedIn (w g x : Int) (hg : 0 < g) (hx : 4*g ≤ x)
    (hx' : x ≤ w-5*g) (p : Bool) : play w (block g p) x = x := by
  rw [uneditedForm w g x hg (by omega) (by omega) (by omega)]
  cases p <;> simp <;> omega

theorem R8 (w g : Int) (hg : 0 < g) (hw : 12*g ≤ w) :
    (∀ p, play w (block g p) (w-6*g) = w-6*g) ∧
    (∀ p, play w (block g p) (w-8*g) = w-8*g) ∧
    (∀ p, play w (block g p) (w-5*g) = w-5*g) ∧
    play w (edited g true) (w-6*g) = w-8*g ∧
    play w (edited g false) (w-6*g) = w-5*g := by
  refine ⟨fixedIn _ _ _ hg (by omega) (by omega),fixedIn _ _ _ hg (by omega) (by omega),
    fixedIn _ _ _ hg (by omega) (by omega),?_,?_⟩
  all_goals
    rw [editedForm _ _ _ hg (by omega) (by omega) (by omega)]
    simp
    omega

def train (w g : Int) : List Bool → Int → Int
  | [], z => z
  | p::t, z => train w g t (play w (block g p) z)

theorem trainBound (w g x : Int) (hg : 0 < g) (hw : 9*g ≤ w)
    (hx : 0 ≤ x) (hx' : x ≤ w) (t : List Bool) :
    min x (w-5*g) ≤ train w g t x ∧ train w g t x ≤ w := by
  induction t generalizing x with
  | nil => simp [train]; omega
  | cons p t ih =>
    rw [train, uneditedForm w g x hg hw hx hx']
    cases p <;> simp
    · have j := ih (min (w-4*g) (max (4*g) x)) (by omega) (by omega)
      omega
    · have j := ih (min (w-5*g) (max (4*g) x)) (by omega) (by omega)
      omega

theorem project (w g x : Int) (hg : 0 < g) (hw : 9*g ≤ w)
    (hx : 0 ≤ x) (hx' : x ≤ w) (t : List Bool) :
    play w (block g true) (train w g t x) = min (w-5*g) (max (4*g) x) := by
  induction t generalizing x with
  | nil => exact uneditedForm w g x hg hw hx hx' true
  | cons p t ih =>
    rw [train,uneditedForm w g x hg hw hx hx',ih] <;> split <;> omega
end Revision

namespace Revision
set_option maxHeartbeats 4000000

def query (w g x : Int) (f t : List Bool) (p : Bool) :=
    play w (block g true) (train w g t (play w (edited g p) (train w g f x)))

theorem query_form (w g x : Int) (hg : 0 < g) (hw : 9*g ≤ w)
    (hx : 0 ≤ x) (hx' : x ≤ w) (f t : List Bool) (p : Bool) :
    query w g x f t p =
      max (4*g) (min (if p then w-8*g else w-5*g) (train w g f x + g)) := by
  have hf := trainBound w g x hg hw hx hx' f
  unfold query
  rw [editedForm _ _ _ hg hw (by omega) (by omega), project]
    <;> first | assumption | split <;> omega | omega

theorem R8_interval (w g x y : Int) (hg : 0 < g) (hw : 9*g ≤ w)
    (hx : 0 ≤ x) (hx' : x ≤ w) :
    (∀ f t, query w g x f t true < y ∧ y ≤ query w g x f t false) ↔
    (max (4*g) (w-8*g) < y ∧ y ≤ min (x+g) (w-5*g)) := by
  constructor
  · intro allGood
    have a := allGood [] []
    simp [query_form w g x hg hw hx hx',train] at a
    omega
  · intro cond f t
    have hf := trainBound w g x hg hw hx hx' f
    simp [query_form w g x hg hw hx hx']
    omega

theorem thinP (w g x : Int) (hg : 0 < g) (hw : w ≤ 9*g)
    (hx : 0 ≤ x) (hx' : x ≤ w) :
    play w (block g true) x = max 0 (w-5*g) := by
  simp [play,block,clamp]
  omega

section Automaton
variable {S O : Type}
def applyWord (T : Bool → S → S) : List Bool → S → S
  | [], x => x
  | c::cs, x => applyWord T cs (T c x)

theorem repeat_fixed (T : Bool → S → S) (s : S) (h : ∀ c, T c s = s)
    (bs : List Bool) : applyWord T bs s = s := by
  induction bs with
  | nil => rfl
  | cons c cs ih => rw [applyWord,h,ih]

theorem R9 (T marked : Bool → S → S) (obs : S → O)
    (s : S) (pq : Bool → S) (anchor : ∀ c, T c s=s)
    (stable : ∀ i c, T c (pq i) = pq i)
    (readable : ∀ i, marked i s=pq i)
    (distinct : obs (pq false) ≠ obs (pq true))
    (l r : List Bool) (i : Bool) :
    (obs (applyWord T r (marked i (applyWord T l s))) = obs (pq true)) ↔ i=true := by
  rw [repeat_fixed T s anchor,readable,repeat_fixed T (pq i) (stable i)]
  cases i <;> simp [distinct]
end Automaton

#print axioms R7_up
#print axioms R7_down_reflected
#print axioms R8
#print axioms R8_interval
#print axioms thinP
#print axioms R9
end Revision
