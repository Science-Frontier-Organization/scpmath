import Std

/-!
# Unit-capacity paths and cuts (Paper II, §3)

The two-terminal networks below are represented by edge/path incidence.
In particular parallel copies never identify edges. A cut is exhibited by
a list of edges and a choice of an incident edge for every path. A packing
of the same size certifies minimality (see `Net.minimal`).
-/

namespace FirstBatch.II

abbrev Bits (k : Nat) := Fin k → Bool
abbrev Task (X Y : Type) := X → Y → Bool → Prop

def indexTask (k : Nat) : Task (Bits k) (Fin k) := fun x i b => x i = b

/-- Alice and Bob may preprocess their own inputs independently. -/
def Reduces {X Y U V : Type} (F : Task X Y) (G : Task U V) : Prop :=
  ∃ (f : X → U) (g : Y → V), ∀ x y b, F x y b → G (f x) (g y) b

def SameCost {X Y U V : Type} (F : Task X Y) (G : Task U V) : Prop :=
  Reduces F G ∧ Reduces G F

theorem Reduces.refl {X Y : Type} (F : Task X Y) : Reduces F F :=
  ⟨id, id, fun _ _ _ h => h⟩

theorem Reduces.trans {X Y U V W Z : Type} {F : Task X Y} {G : Task U V}
    {H : Task W Z} (h : Reduces F G) (j : Reduces G H) : Reduces F H := by
  obtain ⟨f, g, hf⟩ := h
  obtain ⟨f', g', hf'⟩ := j
  exact ⟨f' ∘ f, g' ∘ g, fun x y b a => hf' _ _ b (hf x y b a)⟩

theorem SameCost.trans {X Y U V W Z : Type} {F : Task X Y} {G : Task U V}
    {H : Task W Z} (h : SameCost F G) (j : SameCost G H) : SameCost F H :=
  ⟨h.1.trans j.1, j.2.trans h.2⟩

def pad {m n : Nat} (z : Bits m) : Bits n :=
  fun i => if h : i.val < m then z ⟨i.val, h⟩ else false

@[simp] theorem pad_cast {m n : Nat} (h : m ≤ n) (z : Bits m) (i : Fin m) :
    pad z (i.castLE h) = z i := by
  simp [pad, i.isLt]

theorem index_mono {m n : Nat} (h : m ≤ n) : Reduces (indexTask m) (indexTask n) := by
  refine ⟨pad, Fin.castLE h, ?_⟩
  intro z i b hp
  simpa [indexTask] using (pad_cast h z i).trans hp

structure Net where
  Edge : Type
  Path : Type
  Uses : Path → Edge → Prop
  cap : Nat
  pos : 0 < cap
  cut : Fin cap → Edge
  pick : Path → Fin cap
  hit : ∀ p, Uses p (cut (pick p))
  pack : Fin cap → Path
  apart : ∀ i j e, Uses (pack i) e → Uses (pack j) e → i = j

namespace Net

variable (N : Net)

abbrev Paint := N.Edge → Bool

def Mono (x : N.Paint) (p : N.Path) (b : Bool) : Prop :=
  ∀ e, N.Uses p e → x e = b

theorem Mono.unique {N : Net} {x : N.Paint} {p : N.Path} {b c : Bool}
    (h : N.Mono x p b) (g : N.Mono x p c) : b = c :=
  (h _ (N.hit p)).symm.trans (g _ (N.hit p))

@[simp] theorem mono_const (b : Bool) (p : N.Path) :
    N.Mono (fun _ => b) p b := fun _ _ => rfl

def readCut (x : N.Paint) : Bits N.cap := fun i => x (N.cut i)

theorem readCut_correct (x : N.Paint) (p : N.Path) (b : Bool)
    (h : N.Mono x p b) : N.readCut x (N.pick p) = b := h _ (N.hit p)

/-- Paint the path numbered `j` with bit `z j`, using zero off the packing. -/
noncomputable def paintPack (z : Bits N.cap) : N.Paint := by
  classical
  exact fun e => if h : ∃ i, N.Uses (N.pack i) e then z (Classical.choose h) else false

theorem paintPack_correct (z : Bits N.cap) (i : Fin N.cap) :
    N.Mono (N.paintPack z) (N.pack i) (z i) := by
  classical
  intro e he
  have hx : ∃ j, N.Uses (N.pack j) e := ⟨i, he⟩
  simp only [paintPack, dif_pos hx]
  exact congrArg z (N.apart _ _ e (Classical.choose_spec hx) he)

def task : Task N.Paint N.Path := N.Mono

theorem local_equivalence : SameCost N.task (indexTask N.cap) :=
  ⟨⟨N.readCut, N.pick, N.readCut_correct⟩,
   ⟨N.paintPack, N.pack, fun z i _ h => h ▸ N.paintPack_correct z i⟩⟩

/-- A bundle of parallel edges. A path consists of a single edge. -/
def bundle (n : Nat) (hn : 0 < n) : Net where
  Edge := Fin n
  Path := Fin n
  Uses := Eq
  cap := n
  pos := hn
  cut := id
  pick := id
  hit := fun _ => rfl
  pack := id
  apart := fun _ _ _ a b => a.trans b.symm

theorem bundle_mono {n : Nat} {hn : 0 < n} {x : Bits n} {p : Fin n} {b : Bool} :
    (bundle n hn).Mono x p b ↔ x p = b := by
  constructor
  · exact fun h => h p rfl
  · intro h e he
    change p = e at he
    exact he ▸ h

variable (A B : Net)

def parUses : Sum A.Path B.Path → Sum A.Edge B.Edge → Prop
  | .inl p, .inl e => A.Uses p e
  | .inr p, .inr e => B.Uses p e
  | _, _ => False

def serUses (p : A.Path × B.Path) : Sum A.Edge B.Edge → Prop
  | .inl e => A.Uses p.1 e
  | .inr e => B.Uses p.2 e

def parallel : Net where
  Edge := Sum A.Edge B.Edge
  Path := Sum A.Path B.Path
  Uses := parUses A B
  cap := A.cap + B.cap
  pos := Nat.add_pos_left A.pos _
  cut := Fin.addCases (fun i => .inl (A.cut i)) (fun j => .inr (B.cut j))
  pick := Sum.elim (fun p => (A.pick p).castAdd B.cap) (fun p => (B.pick p).natAdd A.cap)
  hit := by
    intro p
    cases p with
    | inl p => simpa only [Sum.elim_inl, Fin.addCases_left, parUses] using A.hit p
    | inr p => simpa only [Sum.elim_inr, Fin.addCases_right, parUses] using B.hit p
  pack := Fin.addCases (fun i => .inl (A.pack i)) (fun j => .inr (B.pack j))
  apart := by
    intro i j e
    refine Fin.addCases (fun l => ?_) (fun r => ?_) i <;>
      refine Fin.addCases (fun l' => ?_) (fun r' => ?_) j <;>
      cases e <;> simp only [Fin.addCases_left, Fin.addCases_right, parUses] <;> intro h g
    · exact congrArg (Fin.castAdd _) (A.apart _ _ _ h g)
    all_goals first | contradiction | exact congrArg (Fin.natAdd _) (B.apart _ _ _ h g)

def series : Net where
  Edge := Sum A.Edge B.Edge
  Path := A.Path × B.Path
  Uses := serUses A B
  cap := min A.cap B.cap
  pos := by have := A.pos; have := B.pos; omega
  cut := fun i =>
    if h : A.cap ≤ B.cap then .inl (A.cut (i.castLE (Nat.min_le_left _ _)))
    else .inr (B.cut (i.castLE (Nat.min_le_right _ _)))
  pick := fun p =>
    if h : A.cap ≤ B.cap then (A.pick p.1).castLE (Nat.le_min.mpr ⟨Nat.le_refl _, h⟩)
    else (B.pick p.2).castLE (Nat.le_min.mpr ⟨Nat.le_of_not_ge h, Nat.le_refl _⟩)
  hit := by
    intro p
    by_cases h : A.cap ≤ B.cap
    · simp only [dif_pos h]
      exact A.hit p.1
    · simp only [dif_neg h]
      exact B.hit p.2
  pack := fun i => (A.pack (i.castLE (Nat.min_le_left _ _)),
                   B.pack (i.castLE (Nat.min_le_right _ _)))
  apart := by
    intro i j e a b
    cases e with
    | inl e => exact by have h := A.apart _ _ e a b; exact Fin.ext (congrArg (@Fin.val A.cap) h)
    | inr e => exact by have h := B.apart _ _ e a b; exact Fin.ext (congrArg (@Fin.val B.cap) h)

theorem series_mono (x : A.Paint) (y : B.Paint) (p : A.Path) (q : B.Path) (b : Bool) :
    (A.series B).Mono (Sum.elim x y) (p, q) b ↔ A.Mono x p b ∧ B.Mono y q b := by
  constructor
  · intro h
    exact ⟨fun e => h (.inl e), fun e => h (.inr e)⟩
  · rintro ⟨h, g⟩ (e | e)
    · exact h e
    · exact g e

theorem parallel_mono_left (x : A.Paint) (y : B.Paint) (p : A.Path) (b : Bool) :
    (A.parallel B).Mono (Sum.elim x y) (.inl p) b ↔ A.Mono x p b := by
  constructor
  · exact fun h e => h (.inl e)
  · rintro h (e | e)
    · exact h e
    · intro h0; exact False.elim h0

theorem parallel_mono_right (x : A.Paint) (y : B.Paint) (q : B.Path) (b : Bool) :
    (A.parallel B).Mono (Sum.elim x y) (.inr q) b ↔ B.Mono y q b := by
  constructor
  · exact fun h e => h (.inr e)
  · rintro h (e | e)
    · intro h0; exact False.elim h0
    · exact h e

end Net
end FirstBatch.II
