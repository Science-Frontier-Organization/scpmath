import Std

/- H1, Bdy1, H5 and Dp4. The family of allowed paths is abstract.
   A path may have multiple occurrences of the same negative test. -/
namespace Phase6B.Conflict

variable {I W A : Type}

def inc (X Y : I → Prop) := ∀ i, X i → Y i
def mono (f : (I → Prop) → Prop) := ∀ X Y, inc X Y → f X → f Y

structure Paths (W I A : Type) where
  pos : W → I → Prop
  seen : W → A → Prop
  label : A → I

variable (G : Paths W I A) (f : (I → Prop) → Prop)

def follows (keep : A → Prop) (w : W) (X : I → Prop) : Prop :=
  inc (G.pos w) X ∧ ∀ a, G.seen w a → keep a → ¬X (G.label a)

def sound (keep : A → Prop) : Prop :=
  ∀ w X, follows G keep w X → f X

def hit (keep : A → Prop) : Prop :=
  ∀ w, ¬f (G.pos w) → ∃ a, G.seen w a ∧ keep a ∧ G.pos w (G.label a)

theorem hit_iff (hf : mono f) (keep : A → Prop) :
    sound G f keep ↔ hit G f keep := by
  constructor
  · intro hs w bad
    apply Classical.byContradiction
    intro miss
    apply bad
    refine hs w (G.pos w) ⟨fun _ h => h, ?_⟩
    intro a seen kept hp
    exact miss ⟨a, seen, kept, hp⟩
  · intro h w X ok
    apply hf (G.pos w) X ok.1
    apply Classical.byContradiction
    intro bad
    obtain ⟨a,seen,kept,hp⟩ := h w bad
    exact ok.2 a seen kept (ok.1 _ hp)

def conflict (w : W) (i : I) :=
  G.pos w i ∧ ∃ a, G.seen w a ∧ G.label a = i

theorem global_iff (hf : mono f) (T : I → Prop) :
    sound G f (fun a => T (G.label a)) ↔
      ∀ w, ¬ f (G.pos w) → ∃ i, conflict G w i ∧ T i := by
  rw [hit_iff G f hf]
  constructor
  · intro h w hw
    obtain ⟨a,s,k,p⟩ := h w hw
    exact ⟨_,⟨p,a,s,rfl⟩,k⟩
  · intro h w hw
    obtain ⟨i,⟨p,a,s,rfl⟩,k⟩ := h w hw
    exact ⟨a,s,k,p⟩

theorem private_guard (hf : mono f)
    (hs : sound G f (fun _ => True)) (a : A)
    (bad : ¬ sound G f (fun b => b ≠ a)) :
    ∃ w, ¬ f (G.pos w) ∧ G.seen w a ∧
         (∀ b, G.seen w b → G.pos w (G.label b) → b = a) ∧
         (∀ i, conflict G w i ↔ i = G.label a) := by
  apply Classical.byContradiction
  intro no
  apply bad
  rw [hit_iff G f hf]
  intro w hw
  apply Classical.byContradiction
  intro none
  have unique : ∀ b, G.seen w b → G.pos w (G.label b) → b = a := by
    intro b h p
    exact Classical.byContradiction (fun n => none ⟨b,h,n,p⟩)
  obtain ⟨b,h,_,p⟩ := (hit_iff G f hf _).mp hs w hw
  have eq := unique b h p
  subst b
  apply no
  refine ⟨w,hw,h,unique,?_⟩
  intro i
  constructor
  · rintro ⟨q,c,hc,rfl⟩
    exact congrArg G.label (unique c hc q)
  · rintro rfl
    exact ⟨p,a,h,rfl⟩

#print axioms hit_iff
#print axioms global_iff
#print axioms private_guard

namespace Horn

variable {V : Type}
abbrev Rules (V : Type) := V → V → V → Prop
inductive derives (X : Rules V) (s : V) : V → Prop where
  | root : derives X s s
  | step {i j k} : derives X s i → derives X s j → X i j k → derives X s k

def sub (X Y : Rules V) := ∀ i j k, X i j k → Y i j k
def minimal (X : Rules V) (s z : V) :=
  derives X s z ∧ ∀ Y, sub Y X → derives Y s z → sub X Y

variable {X Y : Rules V} {s z : V}

theorem productive (hx : minimal X s z) {i j k} (e : X i j k) :
    derives X s i ∧ derives X s j ∧ derives X s k := by
  let W : Rules V := fun u v w => X u v w ∧ derives X s u ∧ derives X s v
  have all : ∀ a, derives X s a → derives W s a := by
    intro a ha
    induction ha with
    | root => exact .root
    | step h1 h2 rule p q => exact .step p q ⟨rule,h1,h2⟩
  have w := hx.2 W (fun _ _ _ h => h.1) (all z hx.1) i j k e
  exact ⟨w.2.1, w.2.2, .step w.2.1 w.2.2 e⟩

theorem eq_escape (hx : minimal X s z) (hy : minimal Y s z)
    (h : ∀ i j k, Y i j k → ¬X i j k → ¬derives X s k) : X = Y := by
  let W : Rules V := fun i j k => X i j k ∧ Y i j k
  have all : ∀ a, derives Y s a → derives X s a → derives W s a := by
    intro a ha
    induction ha with
    | root => exact fun _ => .root
    | @step i j k _ _ e p q =>
      intro hk
      have x : X i j k := Classical.byContradiction (fun n => h i j k e n hk)
      have w := productive hx x
      exact .step (p w.1) (q w.2.1) ⟨x,e⟩
  have gen := all z hy.1 hx.1
  funext i j k
  exact propext ⟨fun x => (hx.2 W (fun _ _ _ p => p.1) gen i j k x).2,
                 fun y => (hy.2 W (fun _ _ _ p => p.2) gen i j k y).1⟩

theorem eq_exterior (hx : minimal X s z) (hy : minimal Y s z)
    (h : ∀ i j k, Y i j k → derives X s i → derives X s j → X i j k) : X = Y := by
  let W : Rules V := fun i j k => X i j k ∧ Y i j k
  have all : ∀ a, derives Y s a → derives X s a ∧ derives W s a := by
    intro a ha
    induction ha with
    | root => exact ⟨.root,.root⟩
    | step _ _ e p q =>
      have x := h _ _ _ e p.1 q.1
      exact ⟨.step p.1 q.1 x, .step p.2 q.2 ⟨x,e⟩⟩
  have gen := (all z hy.1).2
  funext i j k
  exact propext ⟨fun x => (hx.2 W (fun _ _ _ p => p.1) gen i j k x).2,
                 fun y => (hy.2 W (fun _ _ _ p => p.2) gen i j k y).1⟩

#print axioms productive
#print axioms eq_escape
#print axioms eq_exterior
end Horn
end Phase6B.Conflict
