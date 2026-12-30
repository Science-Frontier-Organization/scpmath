import FirstBatch.II.Tracks

/-!
# Ordered partitions and their local uniqueness

A nonempty sequence of blocks records both the ordered partition and the
choices of shapes within every block. The start bits on either side alone
recover it. In particular passing to the union of tasks for a fixed length
does not require communicating a shape identifier.
-/

namespace FirstBatch.II

inductive Blocks (I : Type) where
  | last (i : I)
  | cons (i : I) (tail : Blocks I)

namespace Blocks
variable {I X Y : Type}

def map {J : Type} (f : I → J) : Blocks I → Blocks J
  | .last i => .last (f i)
  | .cons i t => .cons (f i) (map f t)

def sum (f : I → Nat) : Blocks I → Nat
  | .last i => f i
  | .cons i t => f i + sum f t

def least (f : I → Nat) : Blocks I → Nat
  | .last i => f i
  | .cons i t => min (f i) (least f t)

def many (i : I) : Nat → Blocks I
  | 0 => .last i
  | n+1 => .cons i (many i n)

theorem sum_many (i : I) (n : Nat) (f : I → Nat) :
    sum f (many i n) = (n+1) * f i := by
  induction n with
  | zero => simp [many,sum]
  | succ n ih => rw [many,sum,ih,Nat.succ_mul (n+1), Nat.add_comm]

theorem least_many (i : I) (n : Nat) (f : I → Nat) :
    least f (many i n) = f i := by
  induction n with
  | zero => rfl
  | succ n ih => simp [many,least,ih]

def build (F : I → Layer X Y) : Blocks I → Layer X Y
  | .last i => F i
  | .cons i t => (F i).join (build F t)

theorem build_len (F : I → Layer X Y) (w : Blocks I) :
    (build F w).len = w.sum (fun i => (F i).len) := by
  induction w with
  | last i => rfl
  | cons i t ih => exact congrArg (fun k => (F i).len + k) ih

theorem build_par (F : I → Layer X Y) (w : Blocks I) :
    (build F w).P.cap = w.sum (fun i => (F i).P.cap) := by
  induction w with
  | last i => rfl
  | cons i t ih => exact congrArg (fun k => (F i).P.cap + k) ih

theorem build_ser (F : I → Layer X Y) (w : Blocks I) :
    (build F w).S.cap = w.least (fun i => (F i).S.cap) := by
  induction w with
  | last i => rfl
  | cons i t ih => exact congrArg (fun k => min (F i).S.cap k) ih

theorem build_cap (F : I → Layer X Y) (w : Blocks I) :
    (build F w).chart.net.cap =
      min (w.sum (fun i => (F i).P.cap)) (w.least (fun i => (F i).S.cap)) := by
  rw [← build_par, ← build_ser]
  rfl

/-- A concatenation cut into nonempty pieces satisfying the local test `P`. -/
inductive Runs {A : Type} (P : I → List A → Prop) : Blocks I → List A → Prop
  | last {i u} (h : P i u) : Runs P (.last i) u
  | cons {i t u v} (h : P i u) (g : Runs P t v) : Runs P (.cons i t) (u ++ v)

theorem runs_left {F : I → Layer X Y} {w : Blocks I} {x : List X}
    (h : (build F w).left x) : Runs (fun i => (F i).left) w x := by
  induction w generalizing x with
  | last i => exact .last h
  | cons i t ih =>
    simpa only [List.take_append_drop] using
      (Runs.cons (P := fun i => (F i).left) (i := i)
        (u := x.take (F i).len) h.1 (ih (x := x.drop (F i).len) h.2))

theorem runs_right {F : I → Layer X Y} {w : Blocks I} {y : List Y}
    (h : (build F w).right y) : Runs (fun i => (F i).right) w y := by
  induction w generalizing y with
  | last i => exact .last h
  | cons i t ih =>
    simpa only [List.take_append_drop] using
      (Runs.cons (P := fun i => (F i).right) (i := i)
        (u := y.take (F i).len) h.1 (ih (y := y.drop (F i).len) h.2))

variable {A : Type} {P : I → Track A → Prop}

def firstLen (w : Track A) := (flags w).tail.idxOf true + 1

theorem firstLen_single {u : Track A} (h : Head true (flags u)) :
    firstLen u = u.length := by
  have he : (flags u).length = u.length := List.length_map _
  unfold firstLen
  rw [← he]
  obtain ⟨n,e⟩ := h
  rw [e]
  simp [List.idxOf_eq_length (show true ∉ List.replicate n false by simp [List.mem_replicate])]

theorem Runs.starts (hs : ∀ i u, P i u → Head true (flags u))
    {w : Blocks I} {u : Track A} (h : Runs P w u) : ∃ v, flags u = true :: v := by
  cases h with
  | last g => obtain ⟨n, e⟩ := hs _ _ g; exact ⟨_,e⟩
  | cons g _ =>
    obtain ⟨n,e⟩ := hs _ _ g
    simp only [flags, List.map_append]
    rw [show List.map Prod.fst _ = _ from e]
    exact ⟨_,rfl⟩

theorem firstLen_append {u v : Track A} {w : Blocks I}
    (hs : ∀ i u, P i u → Head true (flags u))
    (hu : Head true (flags u)) (hv : Runs P w v) :
    firstLen (u ++ v) = u.length := by
  obtain ⟨z,hz⟩ := hv.starts hs
  have he : (flags u).length = u.length := List.length_map _
  unfold firstLen
  rw [show flags (u ++ v) = flags u ++ flags v from List.map_append]
  obtain ⟨n,e⟩ := hu
  rw [← he, e, hz]
  simp [List.idxOf_append, List.mem_replicate]

theorem Runs.ne_nil (hs : ∀ i u, P i u → Head true (flags u))
    {w : Blocks I} {u : Track A} (h : Runs P w u) : u ≠ [] := by
  obtain ⟨v,hv⟩ := h.starts hs
  rintro rfl
  cases hv

theorem Runs.unique
    (hs : ∀ i u, P i u → Head true (flags u))
    (hu : ∀ i j x, P i x → P j x → i = j)
    {w t : Blocks I} {u v : Track A} (h : Runs P w u) (g : Runs P t v)
    (he : u = v) : w = t := by
  induction h generalizing t v with
  | @last i a ha =>
    cases g with
    | last hb =>
      cases he
      exact congrArg Blocks.last (hu _ _ _ ha hb)
    | @cons j t b c hb hc =>
      have hf := congrArg firstLen he
      rw [firstLen_single (hs _ _ ha), firstLen_append hs (hs _ _ hb) hc] at hf
      have := congrArg List.length he
      rw [List.length_append] at this
      exact False.elim (hc.ne_nil hs (List.eq_nil_of_length_eq_zero (by omega)))
  | @cons i w a d ha hd ih =>
    cases g with
    | last hb =>
      have hf := congrArg firstLen he
      rw [firstLen_append hs (hs _ _ ha) hd, firstLen_single (hs _ _ hb)] at hf
      have := congrArg List.length he
      rw [List.length_append] at this
      exact False.elim (hd.ne_nil hs (List.eq_nil_of_length_eq_zero (by omega)))
    | @cons j t b c hb hc =>
      have hf := congrArg firstLen he
      rw [firstLen_append hs (hs _ _ ha) hd, firstLen_append hs (hs _ _ hb) hc] at hf
      obtain ⟨e,f⟩ := List.append_inj he hf
      cases e
      rw [hu _ _ _ ha hb, ih hc f]

end Blocks

/-- Either party can infer the shape from its own starts, with no color tests. -/
def Separated {I X Y : Type} (F : I → Chart X Y) :=
  (∀ i j x, (F i).left x → (F j).left x → i = j) ∧
  (∀ i j y, (F i).right y → (F j).right y → i = j)

variable {I X Y : Type}

def liftL (F : I → Chart X Y) (w : Blocks I) : Chart (NewX X) (LY Y) :=
  (w.build (fun i => (F i).blockL)).chart

def liftR (F : I → Chart X Y) (w : Blocks I) : Chart (NewX X) (RY Y) :=
  (w.build (fun i => (F i).blockR)).chart

theorem Separated.liftL {F : I → Chart X Y} (h : Separated F) : Separated (liftL F) := by
  constructor
  · intro i j x a b
    exact Blocks.Runs.unique (P := fun k => (F k).blockL.left) (fun _ _ h => h.1)
      (fun _ _ _ a b => h.1 _ _ _ a.2 b.2)
      (Blocks.runs_left a) (Blocks.runs_left b) rfl
  · intro i j y a b
    exact Blocks.Runs.unique (P := fun k => (F k).blockL.right) (fun _ _ h => h.1)
      (fun _ _ _ a b => h.2 _ _ _ a.2 b.2)
      (Blocks.runs_right a) (Blocks.runs_right b) rfl

theorem Separated.liftR {F : I → Chart X Y} (h : Separated F) : Separated (liftR F) := by
  constructor
  · intro i j x a b
    exact Blocks.Runs.unique (P := fun k => (F k).blockR.left) (fun _ _ h => h.1)
      (fun _ _ _ a b => h.1 _ _ _ a.2 b.2)
      (Blocks.runs_left a) (Blocks.runs_left b) rfl
  · intro i j y a b
    exact Blocks.Runs.unique (P := fun k => (F k).blockR.right) (fun _ _ h => h.1)
      (fun _ _ _ a b => h.2 _ _ _ a.2 b.2)
      (Blocks.runs_right a) (Blocks.runs_right b) rfl

end FirstBatch.II
