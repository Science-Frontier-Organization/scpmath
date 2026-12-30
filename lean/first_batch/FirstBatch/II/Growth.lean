import FirstBatch.II.Rows
import Mathlib.Data.Fintype.Option

/-!
# Total functions, part II. Growth of a regular language

Two different equal-length return words at a useful state give independent
choices on an arithmetic progression. Otherwise each state can be removed
after its last visit. Recording that visit time and the letter of departure
uses a fixed number of entries and gives a polynomial counting bound.
-/

namespace FirstBatch.II
namespace Machine

variable {X : Type} (A : Machine X Prop)

def run (q : A.Q) (w : List X) := w.foldl A.step q

@[simp] theorem run_nil (q : A.Q) : A.run q [] = q := rfl
@[simp] theorem run_cons (q : A.Q) (a : X) (w : List X) :
    A.run q (a::w) = A.run (A.step q a) w := rfl
@[simp] theorem run_append (q : A.Q) (u v : List X) :
    A.run q (u ++ v) = A.run (A.run q u) v := List.foldl_append

def Access (q : A.Q) := ∃ u, A.run A.start u = q

def Thin := ∀ q, A.Access q → (∃ w, A.out (A.run q w)) →
  ∀ u v, A.run q u = q → A.run q v = q → u.length = v.length → u = v

/-- Decomposition at the last return to q. -/
structure Last (q : A.Q) (w : List X) where
  pre : List X
  post : List X
  eqn : w = pre ++ post
  loop : A.run q pre = q
  gone : ∀ u v, post = u ++ v → u ≠ [] → A.run q u ≠ q

noncomputable def lastReturn (q : A.Q) (w : List X) : A.Last q w := by
  classical
  let P := fun n => ∃ u v, w = u ++ v ∧ A.run q u = q ∧ u.length = n
  let m := Nat.findGreatest P w.length
  have h : P m := Nat.findGreatest_spec (P := P) (Nat.zero_le w.length)
    ⟨[],w,rfl,rfl,rfl⟩
  apply Classical.choice
  obtain ⟨u,v,he,hu,hl⟩ := h
  refine ⟨⟨u,v,he,hu,?_⟩⟩
  intro a b hpost ha hex
  have eq : w = (u++a) ++ b := by rw [he,hpost,List.append_assoc]
  have g : P (u++a).length := ⟨_,_,eq,by rw [run_append,hu,hex],rfl⟩
  have bad : (u++a).length ≤ m := Nat.le_findGreatest (P := P)
    (by rw [eq,List.length_append (as := u ++ a) (bs := b)]; omega) g
  rw [List.length_append,hl] at bad
  exact ha (List.eq_nil_of_length_eq_zero (by omega))

def Valid (q : A.Q) (T : Finset A.Q) (n : ℕ) (w : List X) :=
  w.length ≤ n ∧ A.out (A.run q w) ∧
  ∀ u v, w = u ++ v → A.run q u ∈ T

variable {A} {q : A.Q} {w : List X} {n : ℕ} {T : Finset A.Q}

theorem Valid.mem (h : A.Valid q T n w) : q ∈ T := h.2.2 [] w rfl

theorem Valid.short (h : A.Valid q T n w) (d : A.Last q w) : d.pre.length ≤ n := by
  have g := h.1
  rw [d.eqn,List.length_append] at g
  omega

theorem Valid.rest [DecidableEq A.Q] (h : A.Valid q T n w) (d : A.Last q w)
    {a : X} {u : List X} (e : d.post = a::u) :
    A.Valid (A.step q a) (T.erase q) n u := by
  have hw : w = d.pre ++ a::u := d.eqn.trans (congrArg (List.append d.pre) e)
  have g := h.1
  have j := h.2.1
  rw [hw,List.length_append,List.length_cons] at g
  rw [hw,run_append,d.loop,run_cons] at j
  refine ⟨by omega,j,?_⟩
  intro p z hp
  have e' : d.post = (a::p) ++ z := by rw [e,hp]; rfl
  have ne := d.gone _ _ e' (by simp)
  have m := h.2.2 (d.pre ++ a::p) z (d.eqn.trans (by rw [e',List.append_assoc]))
  rw [run_append,d.loop,run_cons] at m
  exact Finset.mem_erase.mpr ⟨ne,m⟩

abbrev Tag (X : Type) (n : ℕ) := Fin (n+1) × Option X
abbrev Record (X : Type) (n m : ℕ) := Fin m → Tag X n

private def restRecord {m : ℕ} (f : X → List X → Record X n m) :
    List X → Record X n m
  | [] => fun _ => (⟨0,Nat.succ_pos _⟩,none)
  | a::u => f a u

private def record {m : ℕ} (f : X → List X → Record X n m) (A : Machine X Prop)
    (q : A.Q) (d : ∀ w, A.Last q w) (w : List X) : Record X n (m+1) :=
  Fin.cases (⟨min (d w).pre.length n, Nat.lt_succ_of_le (min_le_right _ _)⟩,
    (d w).post.head?) (restRecord f (d w).post)

theorem Thin.encoder (h : A.Thin) (n m : ℕ) (q : A.Q) (T : Finset A.Q)
    (ha : A.Access q) (size : T.card ≤ m) :
    ∃ f : List X → Record X n m,
      ∀ u v, A.Valid q T n u → A.Valid q T n v → f u = f v → u = v := by
  classical
  induction m generalizing q T with
  | zero =>
    refine ⟨fun _ => Fin.elim0,?_⟩
    intro u v hu _ _
    have g := Finset.card_pos.mpr (show T.Nonempty from ⟨q,hu.mem⟩)
    omega
  | succ m ih =>
    by_cases hq : q ∈ T
    · have g : (T.erase q).card ≤ m := by rw [Finset.card_erase_of_mem hq]; omega
      have reach : ∀ a, A.Access (A.step q a) := by
        intro a
        obtain ⟨p,hp⟩ := ha
        exact ⟨p ++ [a],by rw [run_append,hp]; rfl⟩
      have H := fun a => ih (A.step q a) (T.erase q) (reach a) g
      let f := fun a => Classical.choose (H a)
      let d := A.lastReturn q
      refine ⟨record f A q d,?_⟩
      intro u v hu hv eq
      have front := congrFun eq 0
      simp only [record,Fin.cases_zero,Prod.mk.injEq,min_eq_left (hu.short (d u)),
        min_eq_left (hv.short (d v))] at front
      have pre := h q ha ⟨u,hu.2.1⟩ _ _ (d u).loop (d v).loop (congrArg Fin.val front.1)
      have rest : restRecord f (d u).post = restRecord f (d v).post := by
        funext i
        simpa only [record,Fin.cases_succ] using congrFun eq i.succ
      have head := front.2
      suffices e : (d u).post = (d v).post by
        exact (d u).eqn.trans (by rw [pre,e,← (d v).eqn])
      cases eu : (d u).post with
      | nil =>
        cases ev : (d v).post <;> simp_all only [List.head?_nil,List.head?_cons,
          reduceCtorEq]
      | cons a x =>
        cases ev : (d v).post with
        | nil => rw [eu,ev] at head; cases head
        | cons b y =>
          rw [eu,ev] at head rest
          have ab : a = b := Option.some.inj head
          subst b
          exact congrArg (List.cons a) ((Classical.choose_spec (H a)) _ _
            (hu.rest _ eu) (hv.rest _ ev) rest)
    · exact ⟨fun _ _ => (⟨0,Nat.succ_pos _⟩,none),fun _ _ hu _ _ => False.elim (hq hu.mem)⟩

theorem Thin.count [Finite X] (h : A.Thin) (n : ℕ) :
    countAt A.eval n ≤ ((n+1)*(Nat.card X + 1))^(Nat.card A.Q) := by
  classical
  letI := Fintype.ofFinite A.Q
  letI := Fintype.ofFinite X
  obtain ⟨f,hf⟩ := h.encoder n (Nat.card A.Q) A.start Finset.univ ⟨[],rfl⟩
    (by simp [Nat.card_eq_fintype_card])
  have good : ∀ x : Accepted A.eval n, A.Valid A.start Finset.univ n x.val.val :=
    fun x => ⟨x.val.property.le,x.property,fun _ _ _ => Finset.mem_univ _⟩
  have inj : Function.Injective (fun x : Accepted A.eval n => f x.val.val) :=
    fun {x y} he => Subtype.ext (Subtype.ext (hf _ _ (good x) (good y) he))
  have b := Nat.card_le_card_of_injective _ inj
  unfold countAt
  simpa [Record,Tag,Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_option] using b

end Machine
end FirstBatch.II
