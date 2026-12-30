import Std

/-!
# Finite scans and a repetition lemma

We work with right-to-left summaries, then turn them into left-to-right
deterministic machines by storing an endomorphism of the summary type.
The repetition lemma keeps a finite set of summaries of all prefixes
whose complementary suffix has passed the recursive test.
-/

namespace FirstBatch.II

/-- A small grammar for the state types used below. -/
inductive State : Type → Prop where
  | truth : State Prop
  | bool : State Bool
  | unit : State Unit
  | prod {S T : Type} : State S → State T → State (S × T)
  | fn {S T : Type} : State S → State T → State (S → T)

abbrev Lang (A : Type) := List A → Prop

variable {A B S T : Type}

def Stable (e : List A → S) := ∀ (a : A) (u v : List A),
  e u = e v → e (a :: u) = e (a :: v)

def Reg (P : Lang A) := ∃ S : Type, State S ∧ ∃ e : List A → S,
  Stable e ∧ ∀ u v, e u = e v → (P u ↔ P v)

def Cat (P R : Lang A) (w : List A) := ∃ u v, w = u ++ v ∧ P u ∧ R v

def Slices (e : List A → S) (R : Lang A) (w : List A) (q : S) :=
  ∃ u v, w = u ++ v ∧ e u = q ∧ R v

namespace Reg

variable {P Q R : Lang A}

theorem congr (h : Reg P) (eq : ∀ w, P w ↔ Q w) : Reg Q := by
  rw [show Q = P from funext fun w => propext (eq w).symm]
  exact h

theorem fixed (p : Prop) : Reg (fun _ : List A => p) :=
  ⟨Unit, .unit, fun _ => (), fun _ _ _ _ => rfl, fun _ _ _ => Iff.rfl⟩

theorem neg (h : Reg P) : Reg (fun w => ¬ P w) := by
  obtain ⟨S,hs,e,hg,hp⟩ := h
  exact ⟨S,hs,e,hg,fun _ _ a => not_congr (hp _ _ a)⟩

theorem combine (h : Reg P) (j : Reg Q) (f : Prop → Prop → Prop) :
    Reg (fun w => f (P w) (Q w)) := by
  obtain ⟨S,hs,e,hg,hp⟩ := h
  obtain ⟨T,ht,d,hd,hq⟩ := j
  refine ⟨S × T, .prod hs ht, fun w => (e w,d w), ?_, ?_⟩
  · intro a u v eq
    exact Prod.ext (hg a _ _ (Prod.mk.inj eq).1) (hd a _ _ (Prod.mk.inj eq).2)
  · intro u v eq
    change f (P u) (Q u) ↔ f (P v) (Q v)
    rw [propext (hp _ _ (Prod.mk.inj eq).1), propext (hq _ _ (Prod.mk.inj eq).2)]

theorem inter (h : Reg P) (j : Reg Q) : Reg (fun w => P w ∧ Q w) := h.combine j And
theorem union (h : Reg P) (j : Reg Q) : Reg (fun w => P w ∨ Q w) := h.combine j Or

theorem pull (h : Reg P) (f : B → A) : Reg (fun w => P (w.map f)) := by
  obtain ⟨S,hs,e,hg,hp⟩ := h
  exact ⟨S,hs,fun w => e (w.map f), fun a _ _ eq => hg (f a) _ _ eq,
    fun _ _ eq => hp _ _ eq⟩

theorem nil : Reg (fun w : List A => w = []) :=
  ⟨Prop, .truth, fun w => w = [], fun _ _ _ _ => propext (iff_of_false (by simp) (by simp)),
    fun _ _ h => Iff.of_eq h⟩

/-- A first-letter condition followed by an arbitrary regular test. -/
theorem first (h : Reg P) (f : A → Prop) :
    Reg (fun w => ∃ a u, w = a :: u ∧ f a ∧ P u) := by
  obtain ⟨S,hs,e,hg,hp⟩ := h
  let F : Lang A := fun w => ∃ a u, w = a :: u ∧ f a ∧ P u
  refine ⟨S × Prop, .prod hs .truth, fun w => (e w, F w), ?_,
    fun _ _ h => Iff.of_eq (Prod.mk.inj h).2⟩
  intro a u v eq
  have he := (Prod.mk.inj eq).1
  refine Prod.ext (hg a _ _ he) (propext ?_)
  have aux : ∀ w, F (a::w) ↔ f a ∧ P w := by
    intro w
    constructor
    · rintro ⟨x,t,e,h,g⟩
      obtain ⟨rfl,rfl⟩ := List.cons.inj e
      exact ⟨h,g⟩
    · exact fun h => ⟨a,w,rfl,h⟩
  change F (a::u) ↔ F (a::v)
  rw [aux,aux,hp u v he]

theorem self (h : ∀ a u v, (P u ↔ P v) → (P (a::u) ↔ P (a::v))) : Reg P :=
  ⟨Prop, .truth, P, fun a u v e => propext (h a u v (Iff.of_eq e)), fun _ _ e => Iff.of_eq e⟩

private theorem slicesStep {e : List A → S} (hg : Stable e)
    {a : A} {u v : List A} (h : Slices e R u = Slices e R v)
    (g : R (a :: u) → R (a :: v)) (t : S) :
    Slices e R (a :: u) t → Slices e R (a :: v) t := by
  rintro ⟨w,z,hw,he,hz⟩
  cases w with
  | nil =>
    simp only [List.nil_append] at hw
    subst z
    exact ⟨[], a :: v, rfl, he, g hz⟩
  | cons b w =>
    obtain ⟨rfl,hz'⟩ := List.cons.inj hw
    have sw : Slices e R u (e w) := ⟨w,z,hz',rfl,hz⟩
    rw [h] at sw
    obtain ⟨w',z',hw',he',hz''⟩ := sw
    exact ⟨a :: w',z',by rw [hw']; rfl,(hg a _ _ he').trans he,hz''⟩

private theorem slicesEq {e : List A → S} (hg : Stable e)
    {a : A} {u v : List A} (h : Slices e R u = Slices e R v)
    (g : R (a :: u) ↔ R (a :: v)) : Slices e R (a :: u) = Slices e R (a :: v) :=
  funext fun t => propext ⟨slicesStep hg h g.mp t, slicesStep hg h.symm g.mpr t⟩

private theorem catLeft {e : List A → S} (hp : ∀ u v, e u = e v → (P u ↔ P v))
    {u v : List A} (h : Slices e R u = Slices e R v) : Cat P R u → Cat P R v := by
  rintro ⟨s,t,ht,hs,g⟩
  have sw : Slices e R u (e s) := ⟨s,t,ht,rfl,g⟩
  rw [h] at sw
  obtain ⟨w,z,hw,he,hz⟩ := sw
  exact ⟨w,z,hw,(hp _ _ he).mpr hs,hz⟩

theorem cat (h : Reg P) (j : Reg R) : Reg (Cat P R) := by
  obtain ⟨S,hs,e,hg,hp⟩ := h
  obtain ⟨T,ht,d,hd,hr⟩ := j
  refine ⟨T × (S → Prop), .prod ht (.fn hs .truth), fun w => (d w, Slices e R w), ?_, ?_⟩
  · intro a u v eq
    have he := hd a _ _ (Prod.mk.inj eq).1
    exact Prod.ext he (slicesEq hg (Prod.mk.inj eq).2 (hr _ _ he))
  · intro u v eq
    have he := (Prod.mk.inj eq).2
    exact ⟨catLeft hp he,catLeft hp he.symm⟩

private theorem loopAux {e : List A → S} (hg : Stable e)
    (hp : ∀ u v, e u = e v → (P u ↔ P v)) (hn : ¬ P [])
    (step : ∀ w, R w ↔ Q w ∨ Cat P R w) {a : A} {u v : List A}
    (h : Slices e R u = Slices e R v) (hq : Q (a::u) → Q (a::v)) :
    R (a::u) → R (a::v) := by
  rw [step, step (a::v)]
  rintro (g | ⟨s,t,hst,hs,ht⟩)
  · exact Or.inl (hq g)
  cases s with
  | nil => exact False.elim (hn hs)
  | cons b s =>
    obtain ⟨rfl,hu⟩ := List.cons.inj hst
    have sw : Slices e R u (e s) := ⟨s,t,hu,rfl,ht⟩
    rw [h] at sw
    obtain ⟨w,z,hw,he,hz⟩ := sw
    exact Or.inr ⟨a::w,z,by rw [hw]; rfl,(hp _ _ (hg a _ _ he)).mpr hs,hz⟩

/-- Solve `R = Q ∪ P R` with nonempty prefix pieces. -/
theorem loop (h : Reg P) (j : Reg Q) (hn : ¬ P [])
    (step : ∀ w, R w ↔ Q w ∨ Cat P R w) : Reg R := by
  obtain ⟨S,hs,e,hg,hp⟩ := h
  obtain ⟨T,ht,d,hd,hq⟩ := j
  refine ⟨T × Prop × (S → Prop), .prod ht (.prod .truth (.fn hs .truth)),
    fun w => (d w, R w, Slices e R w), ?_, ?_⟩
  · intro a u v eq
    have he := hd a _ _ (Prod.mk.inj eq).1
    have hsli := (Prod.mk.inj (Prod.mk.inj eq).2).2
    have hr : R (a::u) ↔ R (a::v) :=
      ⟨loopAux hg hp hn step hsli (hq _ _ he).mp,
       loopAux hg hp hn step hsli.symm (hq _ _ he).mpr⟩
    exact Prod.ext he (Prod.ext (propext hr) (slicesEq hg hsli hr))
  · exact fun _ _ eq => Iff.of_eq (Prod.mk.inj (Prod.mk.inj eq).2).1

end Reg

/-- A deterministic finite-state Moore machine, reading from left to right. -/
structure Machine (A O : Type) where
  Q : Type
  small : State Q
  start : Q
  step : Q → A → Q
  out : Q → O

def Machine.eval {O : Type} (M : Machine A O) (w : List A) :=
  M.out (w.foldl M.step M.start)

theorem Reg.machine {P : Lang A} (h : Reg P) :
    ∃ M : Machine A Prop, ∀ w, M.eval w ↔ P w := by
  classical
  obtain ⟨S,hs,e,hg,hp⟩ := h
  let push := fun (a : A) (s : S) =>
    if h : ∃ t, e t = s then e (a :: Classical.choose h) else s
  have push_e : ∀ a t, push a (e t) = e (a::t) := by
    intro a t
    have h : ∃ u, e u = e t := ⟨t,rfl⟩
    simp only [push, dif_pos h]
    exact hg _ _ _ (Classical.choose_spec h)
  let step := fun (f : S → S) (a : A) => f ∘ push a
  have fold : ∀ (w : List A) (f : S → S), w.foldl step f (e []) = f (e w) := by
    intro w
    induction w with
    | nil => exact fun _ => rfl
    | cons a w ih =>
      intro f
      rw [List.foldl_cons, ih]
      simp [step,push_e]
  refine ⟨⟨S → S, .fn hs hs, id, step, fun f => ∃ u, e u = f (e []) ∧ P u⟩, ?_⟩
  intro w
  change (∃ u, e u = w.foldl step id (e []) ∧ P u) ↔ P w
  rw [fold]
  exact ⟨fun ⟨u,hu,g⟩ => (hp u w hu).mp g, fun g => ⟨w,rfl,g⟩⟩

end FirstBatch.II
