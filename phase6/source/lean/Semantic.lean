import Std

/- Finite state-counting inequality for nondeterministic semantic incremental
   table programs.  This file uses no asymptotic pebbling assumption.
   The graph model uses equality edges. An unconditional edge can be replaced
   by the parallel family of all answers on (root,root).
-/
namespace Phase6B.Semantic
open Classical
noncomputable section

variable {A B Q X Y : Type}

def inj (f : A → B) : Prop := ∀ ⦃x y⦄, f x = f y → x = y

structure Program (Q B : Type) where
  init : Q
  accept : Q
  edge : Q → B → B → B → Q → Prop

inductive Reach (G : Program Q B) (t : B → B → B) : Q → Prop
  | root : Reach G t G.init
  | step {u v x y} : Reach G t u → G.edge u x y (t x y) v → Reach G t v

def Closed (t : B → B → B) (R : B) (K : B → Prop) :=
  K R ∧ ∀ x y, K x → K y → K (t x y)

/- Intersecting the closures of all full tables that can reach u gives
   the same test as intersecting the closures of consistent prefixes.
   Unqueried cells of a prefix can all be completed to the root. -/
def SI (G : Program Q B) (R : B) : Prop :=
  ∀ {t u x y z v}, Reach G t u → G.edge u x y z v →
    ∀ K, Closed t R K → K x ∧ K y

def Sound (G : Program Q B) (R T : B) : Prop :=
  ∀ {t}, Reach G t G.accept → ∀ K, Closed t R K → K T

/- An ambient table t conjugates g under f, and the two roots agree.
   The behavior of t outside the image of f is unrestricted. -/
def Lift (g : A → A → A) (f : A → B) (s : A) (t : B → B → B) (R : B) : Prop :=
  f s = R ∧ ∀ x y, t (f x) (f y) = f (g x y)

theorem image_closed {g : A → A → A} {f : A → B} {s : A} {t : B → B → B} {R : B}
    (h : Lift g f s t R) : Closed t R (fun z => ∃ a, f a = z) := by
  refine ⟨⟨s, h.1⟩, ?_⟩
  rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
  exact ⟨g x y, (h.2 x y).symm⟩

/- Trace recorded in the small table's coordinates. -/
inductive Trace (G : Program Q B) (g : A → A → A) (f : A → B) :
    Q → List (A × A) → Q → Prop
  | stop (q) : Trace G g f q [] q
  | more {u v w x y tail} : G.edge u (f x) (f y) (f (g x y)) v →
      Trace G g f v tail w → Trace G g f u ((x,y)::tail) w

variable {G : Program Q B} {g : A → A → A} {f : A → B}
         {s z : A} {t : B → B → B} {R T : B} {u v : Q}

theorem snoc {xs} (p : Trace G g f u xs v) {x y w}
    (e : G.edge v (f x) (f y) (f (g x y)) w) :
    Trace G g f u (xs ++ [(x,y)]) w := by
  induction p with
  | stop _ => exact .more e (.stop _)
  | more e' _ ih => exact .more e' (ih e)

theorem pull (h : SI G R) (d : Lift g f s t R) (r : Reach G t u) :
    ∃ xs, Trace G g f G.init xs u := by
  induction r with
  | root => exact ⟨[], .stop _⟩
  | @step u v a b p e ih =>
    obtain ⟨xs,hxs⟩ := ih
    obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := h p e _ (image_closed d)
    subst a b
    rw [d.2] at e
    exact ⟨_, snoc hxs e⟩

theorem reach_next (d : Lift g f s t R) (r : Reach G t u) {x y}
    (e : G.edge u (f x) (f y) (f (g x y)) v) : Reach G t v := by
  apply Reach.step (x := f x) (y := f y) r
  rwa [d.2]

variable [DecidableEq A]

def put (x : A) (l : List A) := if x ∈ l then l else x::l
theorem put_mem {x y : A} {l : List A} : y ∈ put x l ↔ y = x ∨ y ∈ l := by
  by_cases h : x ∈ l
  · simp only [put, if_pos h]
    exact ⟨Or.inr, fun p => p.elim (fun e => e ▸ h) id⟩
  · simp [put, h]

theorem put_nd {x : A} {l : List A} (h : l.Nodup) : (put x l).Nodup := by
  unfold put
  split
  · assumption
  · exact List.nodup_cons.mpr ⟨by assumption,h⟩

def need (g : A → A → A) : List (A × A) → List A
  | [] => []
  | (x,y)::xs => put x (put y ((need g xs).erase (g x y)))

theorem need_nd (g : A → A → A) (xs : List (A × A)) : (need g xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons e xs ih =>
    cases e
    exact put_nd (put_nd (List.Nodup.erase _ ih))

theorem need_step {a x y : A} {xs} :
    a ∈ need g ((x,y)::xs) ↔ a=x ∨ a=y ∨ (a ∈ need g xs ∧ a ≠ g x y) := by
  simp only [need, put_mem]
  by_cases h : a = g x y
  · subst a
    simp [(need_nd g xs).not_mem_erase (a := g x y)]
  · simp [List.mem_erase_of_ne h, h]

def ban (t : B → B → B) (R a : B) : B → B → B :=
  fun x y => if t x y = a then R else t x y

theorem ban_closed (t : B → B → B) {R a : B} (ne : R ≠ a) :
    Closed (ban t R a) R (fun b => b ≠ a) := by
  refine ⟨ne, ?_⟩
  intro x y _ _
  dsimp [ban]
  split <;> assumption

omit [DecidableEq A] in
theorem ban_step (d : Lift g f s t R) {a x y}
    (r : Reach G (ban t R a) u) (e : G.edge u (f x) (f y) (f (g x y)) v)
    (ne : f (g x y) ≠ a) : Reach G (ban t R a) v := by
  apply Reach.step (x := f x) (y := f y) r
  simpa only [ban,d.2,if_neg ne] using e

theorem ban_not_needed (h : SI G R) (d : Lift g f s t R) (fi : inj f)
    {a : A} (ne : R ≠ f a) {xs} (p : Trace G g f u xs v)
    (r : Reach G (ban t R (f a)) u) : a ∉ need g xs := by
  induction p with
  | stop _ => exact List.not_mem_nil
  | @more u v w x y tail e _ ih =>
    have hn := h r e _ (ban_closed t ne)
    intro ha
    rcases need_step.mp ha with eq | eq | ⟨hm,hd⟩
    · subst a; exact hn.1 rfl
    · subst a; exact hn.2 rfl
    · exact ih (ban_step d r e (fun q => hd (fi q.symm))) hm

/- Marked configurations represented by lists. Duplicate markers would cost
   space separately. The trim rule only deletes markers and reorders them. -/
inductive Mark (g : A → A → A) (s : A) (k : Nat) : List A → Prop
  | empty : Mark g s k []
  | root {l} : Mark g s k l → l.length < k → Mark g s k (s::l)
  | fire {l x y} : Mark g s k l → x ∈ l → y ∈ l → l.length < k →
      Mark g s k (g x y :: l)
  | trim {l l'} : Mark g s k l → l' ⊆ l → l'.Nodup → l'.length ≤ k → Mark g s k l'

def Expensive (g : A → A → A) (s z : A) (k : Nat) :=
  ∀ l, Mark g s k l → z ∉ l

theorem list_bound {l r : List A} (nd : l.Nodup) (h : l ⊆ r) :
    l.length ≤ r.length := by
  induction l generalizing r with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨nx,nt⟩ := List.nodup_cons.mp nd
    have hx := h (List.mem_cons_self (a := x) (l := xs))
    have inc : xs ⊆ r.erase x := by
      intro y hy
      have he : y ≠ x := by intro e; subst y; exact nx hy
      exact (List.mem_erase_of_ne he).mpr (h (List.mem_cons_of_mem _ hy))
    have hlen := ih nt inc
    rw [List.length_erase_of_mem hx] at hlen
    have := List.length_pos_of_mem hx
    simp only [List.length_cons]
    omega

def Cut (G : Program Q B) (g : A → A → A) (s : A) (R : B)
    (u : Q) (f : A → B) (J : List A) : Prop :=
  ∃ t xs, Lift g f s t R ∧ Reach G t u ∧ Trace G g f u xs G.accept ∧ J ⊆ need g xs

def Large (G : Program Q B) (g : A → A → A) (s z : A) (R : B)
    (f : A → B) (l : Nat) : Prop :=
  ∃ u J, Cut G g s R u f J ∧ J.Nodup ∧ J.length = l ∧ s ∉ J ∧ z ∉ J

theorem enough_headroom {xs : List A} {l} (h : (xs.erase s).length < l) :
    xs.length ≤ l := by
  by_cases hs : s ∈ xs
  · rw [List.length_erase_of_mem hs] at h; omega
  · rw [List.erase_of_not_mem hs] at h; omega

theorem cut_high_aux (h : SI G R) (d : Lift g f s t R) (fi : inj f)
    (sf : Sound G R (f z)) (ne : R ≠ f z) {l}
    (exp : Expensive g s z (l+1))
    {xs} (p : Trace G g f u xs v)
    (last : v = G.accept) (r : Reach G t u) (rb : Reach G (ban t R (f z)) u)
    (pm : Mark g s (l+1) (need g xs)) :
    Large G g s z R f l := by
  induction p with
  | stop q =>
    have ra : Reach G (ban t R (f z)) G.accept := last ▸ rb
    exact False.elim (sf ra _ (ban_closed t ne) rfl)
  | @more a b c x y tail e rest ih =>
    let live := need g ((x,y)::tail)
    have nd : live.Nodup := need_nd _ _
    by_cases big : l ≤ (live.erase s).length
    · have S := List.take_subset l (live.erase s)
      have ic : (live.erase s).take l ⊆ live := List.Subset.trans S List.erase_subset
      have hnt := ban_not_needed h d fi ne (.more e rest) rb
      subst c
      exact ⟨a, (live.erase s).take l, ⟨t, _,d,r,.more e rest,ic⟩,
        (List.take_sublist _ _).nodup (nd.erase s), by rw [List.length_take, Nat.min_eq_left big],
        fun hm => nd.not_mem_erase (S hm), fun hm => hnt (ic hm)⟩
    have small := enough_headroom (Nat.lt_of_not_ge big)
    have prod : Mark g s (l+1) (g x y :: live) :=
      .fire pm (need_step.mpr (.inl rfl)) (need_step.mpr (.inr (.inl rfl)))
        (Nat.lt_succ_of_le small)
    have hn : f (g x y) ≠ f z := by
      intro eq
      exact exp _ prod (List.mem_cons.mpr (.inl (fi eq.symm)))
    have sub : need g tail ⊆ g x y :: live := by
      intro j hj
      by_cases he : j = g x y
      · exact List.mem_cons.mpr (.inl he)
      · exact List.mem_cons.mpr (.inr (need_step.mpr (.inr (.inr ⟨hj,he⟩))))
    have hl := list_bound (need_nd _ _) sub
    simp only [List.length_cons] at hl
    exact ih last (reach_next d r e) (ban_step d rb e hn)
      (.trim prod sub (need_nd _ _) (by omega))

theorem cut_high (h : SI G R) (d : Lift g f s t R) (fi : inj f)
    (sf : Sound G R (f z)) (ne : R ≠ f z) {l}
    (exp : Expensive g s z (l+1)) (r : Reach G t G.accept) :
    Large G g s z R f l := by
  obtain ⟨xs,p⟩ := pull h d r
  have sub : need g xs ⊆ [s] := by
    intro a ha
    by_cases he : a = s
    · simp [he]
    have hn : R ≠ f a := fun eq => he (fi (eq.symm.trans d.1.symm))
    exact False.elim (ban_not_needed h d fi hn p .root ha)
  have pm : Mark g s (l+1) [s] := .root .empty (by simp)
  have hl := list_bound (need_nd _ _) sub
  exact cut_high_aux h d fi sf ne exp p rfl .root .root
    (.trim pm sub (need_nd _ _) (Nat.le_trans hl (by simp)))

/- I3: given a representative trace, all assignments with the same outside
   values and cut state share a fresh name. No deterministic continuation
   is presumed, and no answer on the first fresh query is used. -/
def Fixed (D : List (A → B)) (J : List A) : Prop :=
  ∀ f ∈ D, ∀ h ∈ D, ∀ a, a ∉ J → f a = h a

def Arrive (G : Program Q B) (g : A → A → A) (s : A) (R : B)
    (u : Q) (f : A → B) := ∃ t, Lift g f s t R ∧ Reach G t u

theorem common_name (h : SI G R)
    {D : List (A → B)} (fd : f ∈ D) (fi : inj f) {J : List A}
    (agree : Fixed D J) (ne : J ≠ [])
    {xs} (p : Trace G g f u xs v)
    (arr : ∀ e ∈ D, Arrive G g s R u e)
    (live : J ⊆ need g xs) :
    ∃ a, ∀ e ∈ D, ∃ i ∈ J, e i = a := by
  induction p with
  | stop _ =>
    exfalso
    apply ne
    apply List.eq_nil_iff_forall_not_mem.mpr
    exact fun i hi => List.not_mem_nil (live hi)
  | @more u v w x y tail edge _ ih =>
    have both (e) (he : e ∈ D) : (∃ i, e i = f x) ∧ (∃ i, e i = f y) := by
      obtain ⟨t',d,r⟩ := arr e he
      exact h r edge _ (image_closed d)
    have pin (a) (ha : a ∈ J)
        (seen : ∀ e ∈ D, ∃ i, e i = f a) :
        ∃ b, ∀ e ∈ D, ∃ i ∈ J, e i = b := by
      refine ⟨f a, ?_⟩
      intro e he
      obtain ⟨i,hi⟩ := seen e he
      refine ⟨i,?_,hi⟩
      apply Classical.byContradiction
      intro hn
      have hia : i = a := fi ((agree f fd e he i hn).trans hi)
      exact hn (hia.symm ▸ ha)
    by_cases hx : x ∈ J
    · exact pin x hx (fun e he => (both e he).1)
    by_cases hy : y ∈ J
    · exact pin y hy (fun e he => (both e he).2)
    have tail_use (i) (hi : i ∈ J) : i ∈ need g tail ∧ i ≠ g x y := by
      rcases need_step.mp (live hi) with h' | h' | h'
      · exact False.elim (hx (h' ▸ hi))
      · exact False.elim (hy (h' ▸ hi))
      · exact h'
    have hout : g x y ∉ J := fun hh => (tail_use _ hh).2 rfl
    apply ih _ (fun i hi => (tail_use i hi).1)
    intro e he
    obtain ⟨t',d,r⟩ := arr e he
    have edge' : G.edge u (e x) (e y) (e (g x y)) v := by
      rw [agree e he f fd x hx, agree e he f fd y hy, agree e he f fd _ hout]
      exact edge
    exact ⟨t',d,reach_next d r edge'⟩

def select (xs : List X) (p : X → Prop) := xs.filter (fun x => decide (p x))

theorem sel_mem {xs : List X} {p : X → Prop} {a : X} :
    a ∈ select xs p ↔ a ∈ xs ∧ p a := by simp [select]

theorem sel_nd {xs : List X} (h : xs.Nodup) (p : X → Prop) :
    (select xs p).Nodup := List.filter_sublist.nodup h

theorem sel_cons (a : X) (xs : List X) (p : X → Prop) :
    select (a::xs) p = if p a then a :: select xs p else select xs p := by
  simp only [select,List.filter_cons,decide_eq_true_eq]

theorem split_len (xs : List X) (p : X → Prop) :
    (select xs p).length + (select xs (fun a => ¬ p a)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a l ih =>
    rw [sel_cons,sel_cons]
    by_cases h : p a
    · rw [if_pos h, if_neg (not_not.mpr h),List.length_cons,List.length_cons]; omega
    · rw [if_neg h, if_pos h,List.length_cons,List.length_cons]; omega

theorem cover_len (rows : List X) (indices : List Y) (p : Y → X → Prop) (k : Nat)
    (cov : ∀ f ∈ rows, ∃ i ∈ indices, p i f)
    (cap : ∀ i ∈ indices, (select rows (p i)).length ≤ k) :
    rows.length ≤ indices.length * k := by
  induction indices generalizing rows with
  | nil =>
    have he : rows = [] := List.eq_nil_iff_forall_not_mem.mpr (by
      intro f hf
      obtain ⟨i,hi,_⟩ := cov f hf
      exact List.not_mem_nil hi)
    simp [he]
  | cons y ys ih =>
    let rest := select rows (fun f => ¬ p y f)
    have c : ∀ f ∈ rest, ∃ i ∈ ys, p i f := by
      intro f hf
      obtain ⟨hr,hn⟩ := sel_mem.mp hf
      obtain ⟨i,hi,hp⟩ := cov f hr
      rcases List.mem_cons.mp hi with eq | hy
      · subst i; contradiction
      · exact ⟨i,hy,hp⟩
    have chk : ∀ i ∈ ys, (select rest (p i)).length ≤ k := by
      intro i hi
      have hs : rest.Sublist rows := List.filter_sublist
      have hh : (select rest (p i)).Sublist (select rows (p i)) := hs.filter _
      exact Nat.le_trans hh.length_le (cap _ (List.mem_cons_of_mem _ hi))
    have hh := ih rest c chk
    have hk := cap y (List.mem_cons_self)
    have e : (select rows (p y)).length + rest.length = rows.length := split_len _ _
    rw [List.length_cons, Nat.succ_mul]
    omega

def fac : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fac n

theorem at_most_one (xs : List X) (nd : xs.Nodup)
    (h : ∀ a ∈ xs, ∀ b ∈ xs, a=b) : xs.length ≤ 1 := by
  cases xs with
  | nil => simp
  | cons x xs =>
    have h' := (List.nodup_cons.mp nd).1
    have he : xs = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro y hy
      have eq := h x List.mem_cons_self y (List.mem_cons_of_mem x hy)
      subst y; contradiction
    simp [he]

def AtCut (G : Program Q B) (g : A → A → A) (s : A) (R : B) (u : Q)
    (D : List (A → B)) (J : List A) : Prop :=
  ∀ f ∈ D, inj f ∧ Cut G g s R u f J

theorem factorial_bound (h : SI G R)
    (J : List A) (D : List (A → B)) (nd : D.Nodup) (nj : J.Nodup)
    (agree : Fixed D J) (witness : AtCut G g s R u D J) :
    D.length ≤ fac J.length := by
  generalize he : J.length = n
  induction n generalizing D J with
  | zero =>
    apply at_most_one D nd
    intro a ha b hb
    funext i
    exact agree a ha b hb i (by simp [List.length_eq_zero_iff.mp he])
  | succ n ih =>
    by_cases hD : D = []
    · simp [hD]
    obtain ⟨f,fd⟩ : ∃ f, f ∈ D := by
      apply Classical.byContradiction
      intro hn
      exact hD (List.eq_nil_iff_forall_not_mem.mpr (fun e h' => hn ⟨e,h'⟩))
    obtain ⟨fi,t',xs,d,r,p,live⟩ := witness f fd
    have arr : ∀ e ∈ D, Arrive G g s R u e := by
      intro e he'
      obtain ⟨_,t'',_,d',r',_,_⟩ := witness e he'
      exact ⟨t'',d',r'⟩
    obtain ⟨a,ha⟩ := common_name h fd fi agree (by intro h'; simp [h'] at he) p arr live
    rw [fac,← he]
    apply cover_len D J (fun i e => e i = a) (fac n) ha
    intro i hi
    let D' := select D (fun e => e i = a)
    have len : (J.erase i).length = n := by rw [List.length_erase_of_mem hi,he]; rfl
    apply ih (J.erase i) D' (sel_nd nd _) (nj.erase i) _ _ len
    · intro e hd e' hd' j hj
      obtain ⟨m,eq⟩ := sel_mem.mp hd
      obtain ⟨m',eq'⟩ := sel_mem.mp hd'
      by_cases hij : j=i
      · subst j; exact eq.trans eq'.symm
      · exact agree e m e' m' j (fun q => hj ((List.mem_erase_of_ne hij).mpr q))
    · intro e hd
      obtain ⟨ei,t'',ys,d',r',p',live'⟩ := witness e (sel_mem.mp hd).1
      exact ⟨ei,t'',ys,d',r',p',List.Subset.trans List.erase_subset live'⟩

/- I4: count all possible records, including the identity of the live set. -/
def fall : Nat → Nat → Nat
  | _, 0 => 1
  | n, d+1 => n * fall (n-1) d

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => choose n k + choose n (k+1)

def picks : Nat → List X → List (List X)
  | 0, _ => [[]]
  | _+1, [] => []
  | k+1, x::xs => ((picks k xs).map (x :: ·)) ++ picks (k+1) xs

theorem picks_len (xs : List X) (l) :
    (picks l xs).length = choose xs.length l := by
  induction xs generalizing l with
  | nil => cases l <;> rfl
  | cons x xs ih =>
    cases l with
    | zero => rfl
    | succ l => simp only [List.length_cons,picks,choose,List.length_append,List.length_map,ih]

theorem picks_good {xs : List X} (nd : xs.Nodup) {l} {J : List X}
    (p : J ∈ picks l xs) : J.Nodup ∧ J.length=l ∧ J ⊆ xs := by
  induction xs generalizing l J with
  | nil =>
    cases l with
    | zero =>
      simp [picks] at p
      subst J
      simp
    | succ l => simp [picks] at p
  | cons x xs ih =>
    cases l with
    | zero => simp [picks] at p; subst J; simp
    | succ l =>
      obtain ⟨hn,ht⟩ := List.nodup_cons.mp nd
      rcases List.mem_append.mp p with hp | hp
      · obtain ⟨js,hh,he⟩ := List.mem_map.mp hp
        subst J
        obtain ⟨nj,lj,isub⟩ := ih ht hh
        exact ⟨List.nodup_cons.mpr ⟨fun hx => hn (isub hx), nj⟩,
          by simp [lj],List.cons_subset_cons _ isub⟩
      · obtain ⟨nj,lj,isub⟩ := ih ht hp
        exact ⟨nj,lj,fun _ hm => List.mem_cons_of_mem _ (isub hm)⟩

theorem picks_find {xs J : List A} (nj : J.Nodup) (sub : J ⊆ xs) :
    ∃ K ∈ picks J.length xs, K ⊆ J := by
  induction xs generalizing J with
  | nil =>
    have he : J = [] := List.eq_nil_iff_forall_not_mem.mpr
      (fun _ hm => List.not_mem_nil (sub hm))
    subst J; exact ⟨[], List.mem_cons_self, List.Subset.refl _⟩
  | cons x xs ih =>
    by_cases hx : x ∈ J
    · have isub : J.erase x ⊆ xs := by
        intro y hy
        rcases List.mem_cons.mp (sub (List.erase_subset hy)) with eq | hh
        · subst y; exact False.elim (nj.not_mem_erase hy)
        · exact hh
      obtain ⟨K,hK,ic⟩ := ih (nj.erase x) isub
      have he : J.length = (J.erase x).length+1 := by
        rw [List.length_erase_of_mem hx]
        have := List.length_pos_of_mem hx
        omega
      rw [he,picks]
      refine ⟨x::K,List.mem_append.mpr (.inl (List.mem_map.mpr ⟨K,hK,rfl⟩)), ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with eq | hb
      · subst a; exact hx
      · exact List.erase_subset (ic hb)
    · have isub : J ⊆ xs := by
        intro y hy
        rcases List.mem_cons.mp (sub hy) with eq | hh
        · subst y; contradiction
        · exact hh
      obtain ⟨K,hK,ic⟩ := ih nj isub
      refine ⟨K,?_,ic⟩
      cases he : J.length with
      | zero => rw [he] at hK; simpa [picks] using hK
      | succ n => rw [he] at hK; exact List.mem_append.mpr (.inr hK)

theorem count_outside (h : SI G R)
    (J : List A) (nj : J.Nodup)
    (todo : List A) (nt : todo.Nodup)
    (available : List B) (D : List (A → B)) (nd : D.Nodup)
    (arr : AtCut G g s R u D J)
    (fix : ∀ f ∈ D, ∀ e ∈ D, ∀ a, a ∉ J → a ∉ todo → f a = e a)
    (av : ∀ f ∈ D, ∀ a ∈ todo, f a ∈ available) :
    D.length ≤ fall available.length todo.length * fac J.length := by
  induction todo generalizing D available with
  | nil =>
    rw [List.length_nil,fall,Nat.one_mul]
    exact factorial_bound h J D nd nj (fun f hf e he a ha => fix f hf e he a ha List.not_mem_nil) arr
  | cons x xs ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp nt
    rw [List.length_cons,fall,Nat.mul_assoc]
    apply cover_len D available (fun b e => e x = b)
    · exact fun e he => ⟨e x, av _ he _ List.mem_cons_self,rfl⟩
    intro b hb
    let D' := select D (fun f => f x = b)
    rw [← List.length_erase_of_mem hb]
    apply ih ht (available.erase b) D' (sel_nd nd _) (fun f hf => arr f (sel_mem.mp hf).1)
    · intro f hf e he a ha ha'
      obtain ⟨m,ef⟩ := sel_mem.mp hf
      obtain ⟨n,ee⟩ := sel_mem.mp he
      by_cases eq : a=x
      · subst a; exact ef.trans ee.symm
      · exact fix f m e n a ha (by simp [eq,ha'])
    · intro f hf a ha
      obtain ⟨m,ef⟩ := sel_mem.mp hf
      have ne : f a ≠ b := by
        intro eq
        have hh : a = x := (arr f m).1 (eq.trans ef.symm)
        subst a; contradiction
      exact (List.mem_erase_of_ne ne).mpr (av _ m _ (List.mem_cons_of_mem _ ha))

theorem rest_len {base J : List A} (nb : base.Nodup) (nj : J.Nodup) (sub : J ⊆ base) :
    (select base (fun x => x ∉ J)).length = base.length - J.length := by
  have hl := split_len base (fun x => x ∈ J)
  have lo := list_bound nj (r := select base (fun x => x ∈ J))
    (fun _ hm => sel_mem.mpr ⟨sub hm,hm⟩)
  have hi := list_bound (sel_nd nb (fun x => x ∈ J)) (r := J)
    (fun _ hm => (sel_mem.mp hm).2)
  omega

/-- State-counting version of (I), before division by the total number
    of injections. Each member of D need only have one accepted ambient
    table that conjugates the base table, with arbitrary padding. -/
theorem finite_occupancy (h : SI G R) (sf : Sound G R T)
    (ne : R ≠ T) {l : Nat} (exp : Expensive g s z (l+1))
    (states : List Q) (base : List A) (labels : List B)
    (sc : ∀ q, q ∈ states) (bc : ∀ a, a ≠ s → a ≠ z → a ∈ base)
    (nb : base.Nodup)
    (D : List (A → B)) (nd : D.Nodup)
    (accepted : ∀ f ∈ D, inj f ∧ f s = R ∧ f z = T ∧
      (∀ a ∈ base, f a ∈ labels) ∧ ∃ t, Lift g f s t R ∧ Reach G t G.accept) :
    D.length ≤ states.length *
      (choose base.length l * (fall labels.length (base.length-l) * fac l)) := by
  let LargeAt (u : Q) (f : A → B) : Prop :=
    ∃ J, Cut G g s R u f J ∧ J.Nodup ∧ J.length = l ∧ s ∉ J ∧ z ∉ J
  have cov : ∀ f ∈ D, ∃ u ∈ states, LargeAt u f := by
    intro f hf
    obtain ⟨fi,_,ft,_,t,d,ra⟩ := accepted f hf
    obtain ⟨u,J,cut,nj,len,us,uz⟩ :=
      cut_high h d fi (by rwa [ft]) (by rwa [ft]) exp ra
    exact ⟨u,sc u,J,cut,nj,len,us,uz⟩
  apply cover_len D states LargeAt _ cov
  intro u _
  let E := select D (LargeAt u)
  have cov' : ∀ f ∈ E, ∃ J ∈ picks l base, Cut G g s R u f J := by
    intro f hf
    obtain ⟨_,J,⟨t,xs,d,ra,p,live⟩,nj,len,us,uz⟩ := sel_mem.mp hf
    have sub : J ⊆ base := by
      intro a ha
      exact bc a (fun eq => us (eq ▸ ha)) (fun eq => uz (eq ▸ ha))
    obtain ⟨K,hK,ic⟩ := picks_find nj sub
    rw [len] at hK
    exact ⟨K,hK,t,xs,d,ra,p,List.Subset.trans ic live⟩
  rw [← picks_len]
  apply cover_len E (picks l base) (fun J f => Cut G g s R u f J) _ cov'
  intro J hJ
  obtain ⟨nj,len,sub⟩ := picks_good nb hJ
  let todo := select base (fun x => x ∉ J)
  let D' := select E (fun f => Cut G g s R u f J)
  have eq : todo.length = base.length-l := by rw [← len]; exact rest_len nb nj sub
  have inc : D' ⊆ D := by
    intro f hf
    exact (sel_mem.mp (sel_mem.mp hf).1).1
  rw [← eq,← len]
  apply count_outside h J nj todo (sel_nd nb _) labels D' (sel_nd (sel_nd nd _) _)
  · intro f hf
    exact ⟨(accepted f (inc hf)).1,(sel_mem.mp hf).2⟩
  · intro f hf e he a ha hn
    obtain ⟨_,fr,ft,_⟩ := accepted f (inc hf)
    obtain ⟨_,er,et',_⟩ := accepted e (inc he)
    by_cases h1 : a=s
    · subst a; exact fr.trans er.symm
    by_cases h2 : a=z
    · subst a; exact ft.trans et'.symm
    exact False.elim (hn (sel_mem.mpr ⟨bc a h1 h2,ha⟩))
  · intro f hf a ha
    exact (accepted f (inc hf)).2.2.2.1 a (sel_mem.mp ha).1

#print axioms need_step
#print axioms cut_high
#print axioms common_name
#print axioms factorial_bound
#print axioms finite_occupancy
end
end Phase6B.Semantic

namespace Phase6B.Semantic
open Classical
noncomputable section
variable {A B Q X Y : Type}

/- Enumerate all injections from the list of inner points to the available
   labels.  The default function supplies the two fixed endpoints. -/
theorem block_nd (xs : List X) (f : X → List Y) (nd : xs.Nodup)
    (each : ∀ x ∈ xs, (f x).Nodup)
    (disj : ∀ x ∈ xs, ∀ y ∈ xs, ∀ a ∈ f x, a ∈ f y → x = y) :
    (xs.flatMap f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨nx,nt⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons]
    apply List.pairwise_append.mpr
    refine ⟨each x List.mem_cons_self,?_,?_⟩
    · exact ih nt (fun a ha => each a (List.mem_cons_of_mem _ ha))
        (fun a ha b hb => disj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
    · intro a ha b hb eq
      subst b
      obtain ⟨y,hy,hm⟩ := List.mem_flatMap.mp hb
      have hxy := disj x List.mem_cons_self y (List.mem_cons_of_mem _ hy) a ha hm
      subst y; contradiction

theorem block_len (xs : List X) (f : X → List Y) (k : Nat)
    (each : ∀ x ∈ xs, (f x).length=k) :
    (xs.flatMap f).length = xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,each x List.mem_cons_self,
        ih (fun a ha => each a (List.mem_cons_of_mem _ ha)), List.length_cons,Nat.succ_mul,Nat.add_comm]

variable [DecidableEq A]

def assign : List A → List B → (A → B) → List (A → B)
  | [], _, init => [init]
  | x::xs, ys, init =>
    ys.flatMap fun y => assign xs (ys.erase y) (fun a => if a=x then y else init a)

theorem assign_len (xs : List A) (ys : List B) (init : A → B) :
    (assign xs ys init).length = fall ys.length xs.length := by
  induction xs generalizing ys init with
  | nil => rfl
  | cons x xs ih =>
    rw [assign,List.length_cons,fall]
    apply block_len
    intro y hy
    rw [ih,List.length_erase_of_mem hy]

theorem off_assign {xs : List A} {ys : List B} {init f : A → B}
    (h : f ∈ assign xs ys init) {a : A} (ha : a ∉ xs) : f a = init a := by
  induction xs generalizing ys init with
  | nil => simp only [assign,List.mem_singleton] at h; exact congrFun h a
  | cons x xs ih =>
    obtain ⟨y,_,hy⟩ := List.mem_flatMap.mp h
    have ax : a ≠ x := fun he => ha (List.mem_cons.mpr (.inl he))
    exact (ih hy (fun hm => ha (List.mem_cons_of_mem _ hm))).trans (if_neg ax)

theorem assign_nd (xs : List A) (ys : List B) (init : A → B)
    (hx : xs.Nodup) (hy : ys.Nodup) :
    (assign xs ys init).Nodup := by
  induction xs generalizing ys init with
  | nil => simp [assign]
  | cons x xs ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hx
    rw [assign]
    apply block_nd _ _ hy
    · exact fun b _ => ih _ _ ht (hy.erase b)
    · intro a _ b _ f ha hb
      have ea : f x = a := (off_assign ha hn).trans (if_pos rfl)
      have eb : f x = b := (off_assign hb hn).trans (if_pos rfl)
      exact ea.symm.trans eb

theorem assign_range {xs : List A} {ys : List B} {init f : A → B}
    (h : f ∈ assign xs ys init) (nx : xs.Nodup) {a : A} (ha : a ∈ xs) :
    f a ∈ ys := by
  induction xs generalizing ys init with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp nx
    obtain ⟨y,hy,hf⟩ := List.mem_flatMap.mp h
    rcases List.mem_cons.mp ha with e | e
    · subst a
      have eq : f x = y := (off_assign hf hn).trans (if_pos rfl)
      exact eq.symm ▸ hy
    · exact List.erase_subset (ih hf ht e)

theorem assign_inj_on {xs : List A} {ys : List B} {init f : A → B}
    (h : f ∈ assign xs ys init) (nx : xs.Nodup) (ny : ys.Nodup)
    {a b : A} (ha : a ∈ xs) (hb : b ∈ xs) (eq : f a = f b) : a=b := by
  induction xs generalizing ys init with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp nx
    obtain ⟨y,_,hf⟩ := List.mem_flatMap.mp h
    have he : f x = y := (off_assign hf hn).trans (if_pos rfl)
    have hd (i : A) (hi : i ∈ xs) : f i ≠ y := by
      intro hi'
      have hm := assign_range hf ht hi
      rw [hi'] at hm
      exact ny.not_mem_erase hm
    rcases List.mem_cons.mp ha with ea | ea <;> rcases List.mem_cons.mp hb with eb | eb
    · exact ea.trans eb.symm
    · subst a; exact False.elim (hd _ eb (eq.symm.trans he))
    · subst b; exact False.elim (hd _ ea (eq.trans he))
    · exact ih hf ht (ny.erase y) ea eb

theorem all_inj {xs : List A} {ys : List B} {init f : A → B}
    (h : f ∈ assign xs ys init) (nx : xs.Nodup) (ny : ys.Nodup)
    (off : ∀ a, a ∉ xs → init a ∉ ys)
    (diff : ∀ a, a ∉ xs → ∀ b, b ∉ xs → init a = init b → a=b) :
    inj f := by
  intro a b eq
  by_cases ha : a ∈ xs <;> by_cases hb : b ∈ xs
  · exact assign_inj_on h nx ny ha hb eq
  · apply False.elim
    apply off b hb
    rw [← off_assign h hb,← eq]
    exact assign_range h nx ha
  · apply False.elim
    apply off a ha
    rw [← off_assign h ha,eq]
    exact assign_range h nx hb
  · exact diff _ ha _ hb ((off_assign h ha).symm.trans (eq.trans (off_assign h hb)))

def Generates (g : A → A → A) (s z : A) : Prop := ∀ K, Closed g s K → K z
def Complete (G : Program Q B) (R T : B) :=
  ∀ t, Generates t R T → Reach G t G.accept

omit [DecidableEq A] in
theorem some_lift {g : A → A → A} {s z : A} (gen : Generates g s z)
    {f : A → B} (fi : inj f) :
    ∃ t, Lift g f s t (f s) ∧ Generates t (f s) (f z) := by
  let d : B → A := fun b => if h : ∃ a, f a = b then Classical.choose h else s
  have df (a) : d (f a) = a := by
    have ha : ∃ a', f a' = f a := ⟨a,rfl⟩
    dsimp [d]
    rw [dif_pos ha]
    exact fi (Classical.choose_spec ha)
  let t : B → B → B := fun x y => f (g (d x) (d y))
  have lt : Lift g f s t (f s) := by
    refine ⟨rfl,?_⟩
    intro x y
    simp only [t,df]
  refine ⟨t,lt,?_⟩
  intro K hk
  apply gen (fun x => K (f x))
  refine ⟨hk.1,?_⟩
  intro x y hx hy
  exact (lt.2 x y) ▸ hk.2 _ _ hx hy

theorem fall_add (n d l : Nat) :
    fall n (d+l) = fall n d * fall (n-d) l := by
  induction d generalizing n with
  | zero => simp [fall]
  | succ d ih =>
    rw [Nat.succ_add,fall,ih,fall,Nat.mul_assoc]
    rw [Nat.sub_sub, Nat.add_comm 1 d]

theorem fall_last (n k : Nat) : fall n (k+1) = fall n k * (n-k) := by
  rw [fall_add,fall,fall,Nat.mul_one]

theorem fall_pos {n k : Nat} (h : k ≤ n) : 0 < fall n k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    rw [fall_last]
    exact Nat.mul_pos (ih (by omega)) (by omega)

theorem choose_mul_fac (n k : Nat) (hk : k ≤ n) : choose n k * fac k = fall n k := by
  have large : ∀ a b : Nat, a < b → choose a b = 0 := by
    intro a b hab
    induction a generalizing b with
    | zero => cases b with
      | zero => omega
      | succ b => rfl
    | succ a rec =>
      cases b with
      | zero => omega
      | succ b => rw [choose,rec b (by omega),rec (b+1) (by omega)]
  have z (i : Nat) : choose i (i+1) = 0 := large _ _ (by omega)
  induction n generalizing k with
  | zero => have : k = 0 := by omega
            subst k; rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k =>
      have kk : k ≤ n := by omega
      rw [choose,Nat.add_mul,fall]
      have h1 : choose n k * fac (k+1) = (k+1) * fall n k := by
        rw [fac,Nat.mul_left_comm,ih k kk]
      have h2 : choose n (k+1) * fac (k+1) = fall n k * (n-k) := by
        by_cases kl : k+1 ≤ n
        · rw [ih _ kl,fall_last]
        · have : k = n := by omega
          subst k; rw [z, Nat.zero_mul, Nat.sub_self,Nat.mul_zero]
      rw [h1,h2,Nat.mul_comm (fall n k),← Nat.add_mul]
      have he : k+1+(n-k)=n+1 := by omega
      rw [he,Nat.add_sub_cancel]

theorem fall_twice {h n : Nat} (hh : 2*n ≤ h) (l : Nat) :
    2^l * fall n l ≤ fall h l := by
  induction l generalizing h n with
  | zero => simp [fall]
  | succ l ih =>
    rw [Nat.pow_succ,fall,fall]
    have he : 2^l*2*(n*fall (n-1) l) = (2*n)*(2^l*fall (n-1) l) := by ac_rfl
    rw [he]
    exact Nat.mul_le_mul hh (ih (by omega))

theorem state_arithmetic {h n l q : Nat} (hh : 3*n ≤ h) (hl : l ≤ n)
    (bound : fall h n ≤ q * (choose n l * (fall h (n-l) * fac l))) :
    2^l ≤ q := by
  have hb : 0 < fall h (n-l) * fall n l :=
    Nat.mul_pos (fall_pos (by omega)) (fall_pos hl)
  apply Nat.le_of_mul_le_mul_left _ hb
  calc
    _ = fall h (n-l) * (2^l * fall n l) := by ac_rfl
    _ ≤ fall h (n-l) * fall (h-(n-l)) l :=
      Nat.mul_le_mul_left _ (fall_twice (by omega) _)
    _ = fall h n := by rw [← fall_add, Nat.sub_add_cancel hl]
    _ ≤ _ := bound
    _ = _ := by rw [← choose_mul_fac n l hl]; ac_rfl

/-- At least 2^l states.  The base has d inner points, the large table
    at least 3d inner labels.  No cost for the number of branch choices.
    A hard instance needs at least l+2 markers. -/
theorem states_exponential {G : Program Q B}
    {g : A → A → A} {s z : A} {R T : B}
    (si : SI G R) (sf : Sound G R T) (cp : Complete G R T)
    (ne : R ≠ T) (ns : s ≠ z) (gen : Generates g s z)
    {l : Nat} (exp : Expensive g s z (l+1))
    (states : List Q) (base : List A) (labels : List B)
    (sc : ∀ q, q ∈ states) (bc : ∀ a, a ≠ s → a ≠ z → a ∈ base)
    (nb : base.Nodup) (nl : labels.Nodup)
    (sb : s ∉ base) (zb : z ∉ base) (rs : R ∉ labels) (ts : T ∉ labels)
    (enough : 3*base.length ≤ labels.length) (lh : l ≤ base.length) :
    2^l ≤ states.length := by
  let init : A → B := fun a => if a = s then R else T
  have oo (a : A) (ha : a ∉ base) : a=s ∨ a=z := by
    by_cases e : a=s
    · exact .inl e
    · exact .inr (Classical.byContradiction (fun h' => ha (bc _ e h')))
  have off : ∀ a, a ∉ base → init a ∉ labels := by
    intro a _
    dsimp [init]
    split <;> assumption
  have di : ∀ a, a ∉ base → ∀ b, b ∉ base → init a = init b → a=b := by
    intro a ha b hb hab
    rcases oo a ha with rfl | rfl <;> rcases oo b hb with rfl | rfl <;>
      simp [init,Ne.symm ns,ne,Ne.symm ne] at hab ⊢
  let D := assign base labels init
  apply state_arithmetic enough lh
  rw [← assign_len base labels init]
  apply finite_occupancy si sf ne exp states base labels sc bc nb D (assign_nd _ _ _ nb nl)
  intro f hf
  have fi := all_inj hf nb nl off di
  have fs : f s = R := (off_assign hf sb).trans (if_pos rfl)
  have fz : f z = T := (off_assign hf zb).trans (if_neg ns.symm)
  obtain ⟨t',lt,ge⟩ := some_lift gen fi
  rw [fs] at lt
  rw [fs,fz] at ge
  exact ⟨fi,fs,fz,fun _ h' => assign_range hf nb h',t',lt,cp _ ge⟩

#print axioms states_exponential
end
end Phase6B.Semantic

namespace Phase6B.Semantic
open Classical
noncomputable section
variable {A B Q : Type}

/- A literal version of GKM Definition 3.6. The ordered queries of a
   consistent prefix, with answers supplied by its witnessing table,
   are precisely a Trace with id embedding. -/
def PrefixSI (G : Program Q B) (R : B) : Prop :=
  ∀ (t : B → B → B) {u xs a b c v},
    Trace G t id G.init xs u → G.edge u a b c v →
    ∀ K : B → Prop, K R → (∀ i j, (i,j) ∈ xs → K i → K j → K (t i j)) →
      K a ∧ K b

theorem record {G : Program Q B} {t : B → B → B} {u} (h : Reach G t u) :
    ∃ xs, Trace G t id G.init xs u := by
  induction h with
  | root => exact ⟨[],.stop _⟩
  | @step u v x y _ e ih =>
    obtain ⟨xs,hxs⟩ := ih
    exact ⟨_,snoc hxs (x := x) (y := y) e⟩

theorem replay {G : Program Q B} {t t' : B → B → B} {u v xs}
    (p : Trace G t id u xs v) (r : Reach G t' u)
    (agree : ∀ i j, (i,j) ∈ xs → t' i j = t i j) : Reach G t' v := by
  induction p with
  | stop _ => exact r
  | @more u v w x y tail e _ ih =>
    apply ih _ (fun i j he => agree i j (List.mem_cons_of_mem _ he))
    apply Reach.step (x := x) (y := y) r
    rw [agree _ _ List.mem_cons_self]
    exact e

theorem prefix_equivalence (G : Program Q B) (R : B) :
    PrefixSI G R ↔ SI G R := by
  constructor
  · intro h t u x y z v r e K cl
    obtain ⟨xs,p⟩ := record r
    exact h t p e K cl.1 (fun i j _ => cl.2 i j)
  · intro h t u xs x y z v p e K kr fire
    let t' := fun i j => if (i,j) ∈ xs then t i j else R
    have r : Reach G t' u := replay p .root (fun i j hm => if_pos hm)
    apply h r e K
    refine ⟨kr,?_⟩
    intro i j ki kj
    dsimp [t']
    split
    · exact fire _ _ (by assumption) ki kj
    · exact kr

/- A duplicate-free marker game. Trimming represents an arbitrary sequence
   of removals and a reordering of the list of distinct markers. -/
inductive SetMark (g : A → A → A) (s : A) (k : Nat) : List A → Prop
  | empty : SetMark g s k []
  | root {l} : SetMark g s k l → s ∉ l → l.length < k → SetMark g s k (s::l)
  | fire {l x y} : SetMark g s k l → x ∈ l → y ∈ l → g x y ∉ l → l.length < k →
      SetMark g s k (g x y :: l)
  | trim {l l'} : SetMark g s k l → l' ⊆ l → l'.Nodup → SetMark g s k l'

variable [DecidableEq A]
def distinct : List A → List A
  | [] => []
  | x::xs => put x (distinct xs)

theorem distinct_mem {x : A} {xs} : x ∈ distinct xs ↔ x ∈ xs := by
  induction xs with
  | nil => rfl
  | cons a l ih => rw [distinct,put_mem,ih,List.mem_cons]

theorem distinct_nd (xs : List A) : (distinct xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a l ih => exact put_nd ih

theorem strip_mark {g : A → A → A} {s : A} {k xs} (mk : Mark g s k xs) :
    SetMark g s k (distinct xs) := by
  induction mk with
  | empty => exact .empty
  | @root xs _ hl ih =>
    have le := list_bound (distinct_nd xs) (r := xs) (fun _ ha => distinct_mem.mp ha)
    rw [distinct,put]
    split
    · exact ih
    · exact .root ih (by assumption) (by omega)
  | @fire xs a b _ ha hb hl ih =>
    have le := list_bound (distinct_nd xs) (r := xs) (fun _ hm => distinct_mem.mp hm)
    rw [distinct,put]
    split
    · exact ih
    · exact .fire ih (distinct_mem.mpr ha) (distinct_mem.mpr hb) (by assumption) (by omega)
  | trim _ sub _ _ ih =>
    exact .trim ih (fun _ hm => distinct_mem.mpr (sub (distinct_mem.mp hm))) (distinct_nd _)

/-- The finite lower bound, taking consistent prefixes and distinct markers
    as in the original model. Every hypothesis is displayed explicitly. -/
theorem gkm_bound {G : Program Q B}
    {g : A → A → A} {s z : A} {R T : B}
    (si : PrefixSI G R) (sf : Sound G R T) (cp : Complete G R T)
    (ne : R ≠ T) (ns : s ≠ z) (gen : Generates g s z)
    {l : Nat} (hard : ∀ L, SetMark g s (l+1) L → z ∉ L)
    (states : List Q) (base : List A) (labels : List B)
    (sc : ∀ q, q ∈ states) (bc : ∀ a, a ≠ s → a ≠ z → a ∈ base)
    (nb : base.Nodup) (nl : labels.Nodup)
    (sb : s ∉ base) (zb : z ∉ base) (rs : R ∉ labels) (ts : T ∉ labels)
    (enough : 3*base.length ≤ labels.length) (lh : l ≤ base.length) :
    2^l ≤ states.length := by
  have price : Expensive g s z (l+1) :=
    fun _ mk hm => hard _ (strip_mark mk) (distinct_mem.mpr hm)
  exact states_exponential ((prefix_equivalence G R).mp si) sf cp ne ns gen price
    states base labels sc bc nb nl sb zb rs ts enough lh

#print axioms prefix_equivalence
#print axioms strip_mark
#print axioms gkm_bound
end
end Phase6B.Semantic
