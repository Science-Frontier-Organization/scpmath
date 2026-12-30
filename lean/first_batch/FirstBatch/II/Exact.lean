import FirstBatch.II.Finite

/-! # Deterministic communication, messages, and the conflict graph. -/

namespace FirstBatch.II
open Function
variable {X Y U V M O : Type} {k n b : ℕ}

abbrev Problem (X Y O : Type) := X → Y → O → Prop

def Exact (H : Problem X Y O) (M : Type) :=
  ∃ (enc : X → M) (dec : M → Y → O), ∀ x y o, H x y o → dec (enc x) y = o

def Deterministic (H : Problem X Y O) (n : ℕ) := Exact H (Bits n)

noncomputable def minCost (P : ℕ → Prop) : ℕ := by
  classical
  exact if h : ∃ n, P n then Nat.find h else 0

theorem minCost.spec {P : ℕ → Prop} (h : ∃ n, P n) : P (minCost P) := by
  classical
  simp only [minCost,dif_pos h]
  exact Nat.find_spec h

theorem minCost.le {P : ℕ → Prop} {n : ℕ} (h : P n) : minCost P ≤ n := by
  classical
  simp only [minCost,dif_pos (show ∃ m, P m from ⟨n,h⟩)]
  exact Nat.find_min' _ h

theorem minCost.eq {P : ℕ → Prop} {n : ℕ} (h : P n) (g : ∀ m, P m → n ≤ m) :
    minCost P = n := Nat.le_antisymm (minCost.le h) (g _ (minCost.spec ⟨n,h⟩))

noncomputable def D (H : Problem X Y O) := minCost (Deterministic H)

theorem Exact.change_alphabet {H : Problem X Y O} {N : Type} [Nonempty O]
    (h : Exact H M) (f : M ↪ N) : Exact H N := by
  classical
  obtain ⟨enc,dec,h⟩ := h
  let read := fun (v : N) (y : Y) =>
    if g : ∃ m, f m = v then dec (Classical.choose g) y else Classical.arbitrary O
  refine ⟨f ∘ enc,read,?_⟩
  intro x y o g
  have ex : ∃ m, f m = f (enc x) := ⟨enc x,rfl⟩
  simp only [comp_apply,read,dif_pos ex,f.injective (Classical.choose_spec ex)]
  exact h _ _ _ g

theorem Exact.send_all [Finite X] [Nonempty O] {H : Problem X Y O}
    (h : ∀ x y a b, H x y a → H x y b → a = b) (bound : Nat.card X ≤ 2^n) :
    Deterministic H n := by
  classical
  have g : Exact H X := by
    obtain ⟨f,hf⟩ := partial_map (H := fun z : X × Y => H z.1 z.2)
      (Classical.arbitrary O) (fun _ => h _ _)
    exact ⟨id,fun x y => f (x,y),fun x y _ a => hf (x,y) _ a⟩
  letI := Fintype.ofFinite X
  obtain ⟨f⟩ := Embedding.nonempty_of_card_le (α := X) (β := Bits n)
    (by simpa [Nat.card_eq_fintype_card,Bits,Fintype.card_fun] using bound)
  exact g.change_alphabet f

theorem Reduces.exact {F : Task X Y} {G : Task U V} (h : Reduces F G)
    (g : Exact G M) : Exact F M := by
  obtain ⟨a,d,hr⟩ := h
  obtain ⟨f,e,hg⟩ := g
  exact ⟨f ∘ a,fun m y => e m (d y),fun x y b hx => hg _ _ _ (hr x y b hx)⟩

theorem SameCost.D_eq {F : Task X Y} {G : Task U V} (h : SameCost F G) :
    D F = D G := by
  have e : Deterministic F = Deterministic G :=
    funext fun _ => propext ⟨h.2.exact,h.1.exact⟩
  exact congrArg minCost e

theorem index_exact (k : ℕ) : Deterministic (indexTask k) k :=
  ⟨id,fun z i => z i,fun _ _ _ h => h⟩

theorem index_messages [Finite M] (h : Exact (indexTask k) M) :
    2^k ≤ Nat.card M := by
  obtain ⟨f,g,h⟩ := h
  have inj : Injective f := by
    intro z w e
    funext i
    exact (h z i _ rfl).symm.trans ((congrArg (fun m => g m i) e).trans (h w i _ rfl))
  simpa using Nat.card_le_card_of_injective f inj

theorem index_D (k : ℕ) : D (indexTask k) = k := by
  apply minCost.eq (P := Deterministic (indexTask k)) (index_exact k)
  intro m h
  have bound := index_messages h
  rw [card_bits] at bound
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bound

theorem Pattern.deterministic (A : Pattern) (hn : 0 < n) : D (A.task n) = A.k n :=
  (A.local_index hn).D_eq.trans (index_D _)

/-- Two distinct promised answers are witnessed by one query. -/
def Conflict (F : Task X Y) (x x' : X) :=
  ∃ y b c, F x y b ∧ F x' y c ∧ b ≠ c

def Coloring (F : Task X Y) (C : Type) :=
  ∃ f : X → C, ∀ x x', Conflict F x x' → f x ≠ f x'

def Clique (F : Task X Y) (C : Type) :=
  ∃ f : C → X, ∀ i j, i ≠ j → Conflict F (f i) (f j)

theorem Conflict.symm {F : Task X Y} {x x' : X} (h : Conflict F x x') :
    Conflict F x' x := by
  obtain ⟨y,b,c,h,g,d⟩ := h
  exact ⟨y,c,b,g,h,d.symm⟩

theorem Functional.irrefl {F : Task X Y} (h : Functional F) (x : X) :
    ¬ Conflict F x x := by
  rintro ⟨y,b,c,a,d,ne⟩
  exact ne (h _ _ _ _ a d)

theorem coloring_iff {F : Task X Y} : Coloring F M ↔ Exact F M := by
  constructor
  · rintro ⟨f,h⟩
    let H := fun (z : M × Y) (b : Bool) => ∃ x, f x = z.1 ∧ F x z.2 b
    have uniq : ∀ z b c, H z b → H z c → b = c := by
      rintro ⟨m,y⟩ b c ⟨x,hx,g⟩ ⟨x',hx',g'⟩
      exact Classical.byContradiction (fun ne => h _ _ ⟨y,b,c,g,g',ne⟩ (hx.trans hx'.symm))
    obtain ⟨d,hd⟩ := partial_map false uniq
    exact ⟨f,fun m y => d (m,y),fun x y b a => hd (f x,y) b ⟨x,rfl,a⟩⟩
  · rintro ⟨f,g,h⟩
    refine ⟨f,?_⟩
    rintro x x' ⟨y,b,c,a,d,ne⟩ e
    exact ne ((h x y b a).symm.trans ((congrArg (fun m => g m y) e).trans (h x' y c d)))

theorem Reduces.clique {F : Task X Y} (h : Reduces (indexTask k) F) :
    Clique F (Bits k) := by
  obtain ⟨f,g,h⟩ := h
  refine ⟨f,?_⟩
  intro z w ne
  have e : ∃ i, z i ≠ w i := by
    by_contra a
    exact ne (funext fun i => Classical.byContradiction (fun b => a ⟨i,b⟩))
  obtain ⟨i,d⟩ := e
  exact ⟨g i,z i,w i,h z i _ rfl,h w i _ rfl,d⟩

theorem SameCost.graph {F : Task X Y} (h : SameCost F (indexTask k)) :
    Clique F (Bits k) ∧ Coloring F (Bits k) :=
  ⟨h.2.clique,coloring_iff.mpr (h.1.exact (index_exact _))⟩

theorem clique_le_coloring {F : Task X Y} {C : Type} [Finite M]
    (a : Clique F C) (d : Coloring F M) : Nat.card C ≤ Nat.card M := by
  obtain ⟨f,h⟩ := a
  obtain ⟨g,j⟩ := d
  exact Nat.card_le_card_of_injective (g ∘ f)
    (fun {_ _} he => Classical.byContradiction (fun ne => j _ _ (h _ _ ne) he))

end FirstBatch.II
