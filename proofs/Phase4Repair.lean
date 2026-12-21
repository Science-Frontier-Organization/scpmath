import Std
/- No mathlib. Standalone formalization for SCPmath Phase 4 Repair:
   1. Part 1 (Bug A fix): Reachable dead-state padding (PadState) and redundant
      history-alphabet padding (AlphaPad) over the Phase 2 GEN tree automaton
      A(S, op, B, t), proving:
      - All padded states remain reachable by unmarked trees of size ≤ 5.
      - Exact automaton homomorphism projection preserves evalU, evalM,
        answer-table sets per skeleton, and R_pair^(≤ k) on original states.
      - Alphabet padding preserves answer-table sets and ≤ c-node reachability
        for any total deterministic tree automaton.
   2. Part 2 (Bug B counterexamples): Explicit 5-state binary automata A_first1
      and A_ge1 showing that "no linear spine template" does NOT imply O(1)
      summary space:
      - On leftComb m (HS = 1, size = 2m + 1), both yield m + 1 pairwise
        distinct single-mark answer tables (exact space Θ(log N)).
      - On EVERY skeleton S of ANY HS, both yield at most leftDepth(S) + 1
        distinct answer tables (hence B_≤(N) = O(log N) = o(N), no Θ(N) demand).
   3. Part 3 (Bug C fix): Pure FL (t, g)-copy strict layering equivalence
      copyLayerEval C x t g = f2Eval C x g whenever f2Depth C g ≤ t (no depth
      computation needed), plus HS preservation under liftShape + spine repeat
      + embedding into PadState. -/
namespace Phase4Repair
set_option maxHeartbeats 2000000

/-! ## Shared tree, shape, HS, and GEN infrastructure -/

def hsStep (a b : Nat) : Nat :=
  if a = b then a + 1 else max a b

theorem hsStep_le_max_succ (a b : Nat) : hsStep a b ≤ max a (b + 1) := by
  unfold hsStep; split <;> omega

inductive Shape where
  | leaf : Shape
  | node : Shape → Shape → Shape
  deriving DecidableEq

def Shape.size : Shape → Nat
  | .leaf => 1
  | .node l r => 1 + l.size + r.size

def Shape.hs : Shape → Nat
  | .leaf => 0
  | .node l r => hsStep l.hs r.hs

inductive Tree (α : Type) where
  | leaf (x : α) : Tree α
  | node (x : α) (l r : Tree α) : Tree α

def Tree.shape {α : Type} : Tree α → Shape
  | .leaf _ => .leaf
  | .node _ l r => .node l.shape r.shape

def mapTree {α β : Type} (f : α → β) : Tree α → Tree β
  | .leaf x => .leaf (f x)
  | .node x l r => .node (f x) (mapTree f l) (mapTree f r)

theorem mapTree_shape {α β : Type} (f : α → β) (T : Tree α) :
    (mapTree f T).shape = T.shape := by
  induction T with
  | leaf _ => rfl
  | node _ l r ihl ihr => simp [mapTree, Tree.shape, ihl, ihr]

inductive Path where
  | here : Path
  | left : Path → Path
  | right : Path → Path
  deriving DecidableEq

def spinePath : Nat → Path
  | 0 => .here
  | k + 1 => .left (spinePath k)

theorem spinePath_inj {j k : Nat} (h : spinePath j = spinePath k) : j = k := by
  induction j generalizing k with
  | zero => cases k with
    | zero => rfl
    | succ k' => simp [spinePath] at h
  | succ j' ih => cases k with
    | zero => simp [spinePath] at h
    | succ k' =>
      simp only [spinePath, Path.left.injEq] at h
      exact congrArg Nat.succ (ih h)

def leftComb : Nat → Shape
  | 0 => .leaf
  | m + 1 => .node (leftComb m) .leaf

def leftDepth : Shape → Nat
  | .leaf => 0
  | .node l _ => leftDepth l + 1

theorem leftComb_size (m : Nat) : (leftComb m).size = 2 * m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [leftComb, Shape.size, ih]; omega

theorem leftComb_hs_zero : (leftComb 0).hs = 0 := rfl

theorem leftComb_hs (m : Nat) (hm : 1 ≤ m) : (leftComb m).hs = 1 := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ m' =>
      have hprev := ih (by omega)
      change hsStep (leftComb (m' + 1)).hs 0 = 1
      rw [hprev]; rfl

/-! ## Part 1: Bug A Fix — Reachable Dead-State Padding & Alphabet Padding -/

inductive GState (S : Type) where
  | elem (s : S) : GState S
  | L : GState S
  | V : GState S
  | W : GState S
  | A : GState S
  | D : GState S
  deriving DecidableEq

inductive GSym (S : Type) where
  | elem (s : S) : GSym S
  | V : GSym S
  | W : GSym S
  | A : GSym S
  | D : GSym S
  deriving DecidableEq

def outState {S : Type} : GState S → Bool
  | .A => true
  | _ => false

section GenAutomaton
variable {S : Type} [DecidableEq S]

def stepU (B : S → Bool) (op : S → S → S) (t : S)
    (ql qr : GState S) (x : GSym S) : GState S :=
  match ql, qr with
  | .L, .L =>
    match x with
    | .elem s => if B s then .elem s else .V
    | _ => .V
  | .L, .V =>
    match x with
    | .elem s => .elem s
    | .W => .W
    | .A => .A
    | .D => .D
    | .V => .D
  | .V, .V => .V
  | .elem u, .elem v => .elem (op u v)
  | .W, .elem r => if r = t then .W else .D
  | .W, .V => .W
  | .A, .elem r => if r = t then .A else .D
  | .A, .V => .A
  | _, _ => .D

def stepM (ql qr : GState S) : GState S :=
  match ql, qr with
  | .W, .V => .A
  | _, _ => .D

def evalU (B : S → Bool) (op : S → S → S) (t : S) : Tree (GSym S) → GState S
  | .leaf _ => .L
  | .node x l r => stepU B op t (evalU B op t l) (evalU B op t r) x

def evalM (B : S → Bool) (op : S → S → S) (t : S) : Tree (GSym S) → Path → GState S
  | .leaf _, _ => .D
  | .node _ l r, .here => stepM (evalU B op t l) (evalU B op t r)
  | .node x l r, .left p => stepU B op t (evalM B op t l p) (evalU B op t r) x
  | .node x l r, .right p => stepU B op t (evalU B op t l) (evalM B op t r p) x

def ansTable (B : S → Bool) (op : S → S → S) (t : S) (T : Tree (GSym S)) : Option Path → Bool
  | none => outState (evalU B op t T)
  | some p => outState (evalM B op t T p)

def RPairLeOrig (B : S → Bool) (op : S → S → S) (t : S) (k : Nat) (p q : GState S) : Prop :=
  ∃ T₁ T₂ : Tree (GSym S), T₁.shape = T₂.shape ∧ T₁.shape.hs ≤ k ∧
    evalU B op t T₁ = p ∧ evalU B op t T₂ = q

/-! ### Reachable Dead-State Padding (`PadState`) -/

inductive PadState (S : Type) (P : Nat) where
  | orig (q : GState S) : PadState S P
  | pad (i : Fin P) : PadState S P
  deriving DecidableEq

inductive PadSym (S : Type) (P : Nat) where
  | orig (x : GSym S) : PadSym S P
  | pad (i : Fin P) : PadSym S P
  deriving DecidableEq

def projState {P : Nat} : PadState S P → GState S
  | .orig q => q
  | .pad _ => .D

def projSym {P : Nat} : PadSym S P → GSym S
  | .orig x => x
  | .pad _ => .D

def embedSym {P : Nat} : GSym S → PadSym S P := .orig

def embedTree {P : Nat} (T : Tree (GSym S)) : Tree (PadSym S P) :=
  mapTree embedSym T

omit [DecidableEq S] in
theorem projSym_embedSym {P : Nat} (x : GSym S) : projSym (embedSym (P := P) x) = x := rfl

omit [DecidableEq S] in
theorem mapTree_proj_embed {P : Nat} (T : Tree (GSym S)) :
    mapTree projSym (embedTree (P := P) T) = T := by
  induction T with
  | leaf x => rfl
  | node x l r ihl ihr =>
    change Tree.node (projSym (embedSym x)) (mapTree projSym (embedTree l)) (mapTree projSym (embedTree r)) = _
    rw [projSym_embedSym, ihl, ihr]

def padStepU {P : Nat} (B : S → Bool) (op : S → S → S) (t : S)
    (ql qr : PadState S P) (x : PadSym S P) : PadState S P :=
  match ql, qr, x with
  | .orig .L, .orig .V, .pad i => .pad i
  | _, _, _ => .orig (stepU B op t (projState ql) (projState qr) (projSym x))

def padStepM {P : Nat} (ql qr : PadState S P) : PadState S P :=
  .orig (stepM (projState ql) (projState qr))

def padOut {P : Nat} (q : PadState S P) : Bool := outState (projState q)

def padEvalU {P : Nat} (B : S → Bool) (op : S → S → S) (t : S) : Tree (PadSym S P) → PadState S P
  | .leaf _ => .orig .L
  | .node x l r => padStepU B op t (padEvalU B op t l) (padEvalU B op t r) x

def padEvalM {P : Nat} (B : S → Bool) (op : S → S → S) (t : S) :
    Tree (PadSym S P) → Path → PadState S P
  | .leaf _, _ => .orig .D
  | .node _ l r, .here => padStepM (padEvalU B op t l) (padEvalU B op t r)
  | .node x l r, .left p => padStepU B op t (padEvalM B op t l p) (padEvalU B op t r) x
  | .node x l r, .right p => padStepU B op t (padEvalU B op t l) (padEvalM B op t r p) x

def padAnsTable {P : Nat} (B : S → Bool) (op : S → S → S) (t : S)
    (T : Tree (PadSym S P)) : Option Path → Bool
  | none => padOut (padEvalU B op t T)
  | some p => padOut (padEvalM B op t T p)

def RPairLePad {P : Nat} (B : S → Bool) (op : S → S → S) (t : S) (k : Nat)
    (p q : PadState S P) : Prop :=
  ∃ T₁ T₂ : Tree (PadSym S P), T₁.shape = T₂.shape ∧ T₁.shape.hs ≤ k ∧
    padEvalU B op t T₁ = p ∧ padEvalU B op t T₂ = q

def padWitnessTree {P : Nat} : PadState S P → Tree (PadSym S P)
  | .orig .L => .leaf (.orig .V)
  | .orig .V => .node (.orig .V) (.leaf (.orig .V)) (.leaf (.orig .V))
  | .orig (.elem s) =>
      .node (.orig (.elem s)) (.leaf (.orig .V)) (.node (.orig .V) (.leaf (.orig .V)) (.leaf (.orig .V)))
  | .orig .W =>
      .node (.orig .W) (.leaf (.orig .V)) (.node (.orig .V) (.leaf (.orig .V)) (.leaf (.orig .V)))
  | .orig .A =>
      .node (.orig .A) (.leaf (.orig .V)) (.node (.orig .V) (.leaf (.orig .V)) (.leaf (.orig .V)))
  | .orig .D =>
      .node (.orig .D) (.leaf (.orig .V)) (.node (.orig .V) (.leaf (.orig .V)) (.leaf (.orig .V)))
  | .pad i =>
      .node (.pad i) (.leaf (.orig .V)) (.node (.orig .V) (.leaf (.orig .V)) (.leaf (.orig .V)))

omit [DecidableEq S] in
theorem padWitnessTree_size_le_5 {P : Nat} (q : PadState S P) :
    (padWitnessTree q).shape.size ≤ 5 := by
  cases q with
  | orig g => cases g <;> simp [padWitnessTree, Tree.shape, Shape.size]
  | pad _ => simp [padWitnessTree, Tree.shape, Shape.size]

theorem padWitnessTree_evalU {P : Nat} (B : S → Bool) (op : S → S → S) (t : S)
    (q : PadState S P) : padEvalU B op t (padWitnessTree q) = q := by
  cases q with
  | orig g => cases g <;> rfl
  | pad _ => rfl

theorem pad_all_states_reachable_le_5 {P : Nat} (B : S → Bool) (op : S → S → S) (t : S)
    (q : PadState S P) :
    ∃ T : Tree (PadSym S P), T.shape.size ≤ 5 ∧ padEvalU B op t T = q :=
  ⟨padWitnessTree q, padWitnessTree_size_le_5 q, padWitnessTree_evalU B op t q⟩

theorem projState_padStepU {P : Nat} (B : S → Bool) (op : S → S → S) (t : S)
    (ql qr : PadState S P) (x : PadSym S P) :
    projState (padStepU B op t ql qr x) =
      stepU B op t (projState ql) (projState qr) (projSym x) := by
  cases ql with
  | pad _ => simp [padStepU, projState]
  | orig g₁ =>
    cases g₁ <;> cases qr with
    | pad _ => simp [padStepU, projState]
    | orig g₂ =>
      cases g₂ <;> cases x <;> simp [padStepU, projState, projSym, stepU]

theorem pad_evalU_proj {P : Nat} (B : S → Bool) (op : S → S → S) (t : S)
    (T : Tree (PadSym S P)) :
    projState (padEvalU B op t T) = evalU B op t (mapTree projSym T) := by
  induction T with
  | leaf _ => rfl
  | node x l r ihl ihr =>
    simp only [padEvalU, mapTree, evalU, projState_padStepU, ihl, ihr]

theorem pad_evalM_proj {P : Nat} (B : S → Bool) (op : S → S → S) (t : S)
    (T : Tree (PadSym S P)) (p : Path) :
    projState (padEvalM B op t T p) = evalM B op t (mapTree projSym T) p := by
  induction T generalizing p with
  | leaf _ => rfl
  | node x l r ihl ihr =>
    cases p with
    | here =>
      change stepM (projState (padEvalU B op t l)) (projState (padEvalU B op t r)) = _
      rw [pad_evalU_proj, pad_evalU_proj]; rfl
    | left p' =>
      simp only [padEvalM, mapTree, evalM, projState_padStepU, ihl, pad_evalU_proj]
    | right p' =>
      simp only [padEvalM, mapTree, evalM, projState_padStepU, pad_evalU_proj, ihr]

theorem pad_ansTable_proj {P : Nat} (B : S → Bool) (op : S → S → S) (t : S)
    (T : Tree (PadSym S P)) :
    padAnsTable B op t T = ansTable B op t (mapTree projSym T) := by
  funext oq
  cases oq with
  | none => simp only [padAnsTable, padOut, ansTable, pad_evalU_proj]
  | some p => simp only [padAnsTable, padOut, ansTable, pad_evalM_proj]

theorem pad_evalU_embed {P : Nat} (B : S → Bool) (op : S → S → S) (t : S)
    (T : Tree (GSym S)) :
    padEvalU B op t (embedTree (P := P) T) = .orig (evalU B op t T) := by
  induction T with
  | leaf _ => rfl
  | node x l r ihl ihr =>
    change padStepU B op t (padEvalU B op t (embedTree l)) (padEvalU B op t (embedTree r)) (.orig x) =
      .orig (stepU B op t (evalU B op t l) (evalU B op t r) x)
    rw [ihl, ihr]
    cases evalU B op t l <;> cases evalU B op t r <;> rfl

theorem pad_ansTable_embed {P : Nat} (B : S → Bool) (op : S → S → S) (t : S)
    (T : Tree (GSym S)) :
    padAnsTable B op t (embedTree (P := P) T) = ansTable B op t T := by
  rw [pad_ansTable_proj, mapTree_proj_embed]

theorem pad_ansTable_set_eq {P : Nat} (B : S → Bool) (op : S → S → S) (t : S)
    (sh : Shape) (f : Option Path → Bool) :
    (∃ T : Tree (PadSym S P), T.shape = sh ∧ padAnsTable B op t T = f) ↔
    (∃ T : Tree (GSym S), T.shape = sh ∧ ansTable B op t T = f) := by
  constructor
  · rintro ⟨T, hsh, hf⟩
    refine ⟨mapTree projSym T, by rw [mapTree_shape, hsh], ?_⟩
    rw [← pad_ansTable_proj, hf]
  · rintro ⟨T, hsh, hf⟩
    refine ⟨embedTree T, by rw [embedTree, mapTree_shape, hsh], ?_⟩
    rw [pad_ansTable_embed, hf]

theorem pad_rpairLe_orig_iff {P : Nat} (B : S → Bool) (op : S → S → S) (t : S)
    (k : Nat) (p q : GState S) :
    RPairLePad (P := P) B op t k (.orig p) (.orig q) ↔ RPairLeOrig B op t k p q := by
  constructor
  · rintro ⟨T₁, T₂, hsh, hhs, h1, h2⟩
    refine ⟨mapTree projSym T₁, mapTree projSym T₂, ?_, ?_, ?_, ?_⟩
    · simp only [mapTree_shape, hsh]
    · simp only [mapTree_shape, hhs]
    · rw [← pad_evalU_proj, h1]; rfl
    · rw [← pad_evalU_proj, h2]; rfl
  · rintro ⟨T₁, T₂, hsh, hhs, h1, h2⟩
    refine ⟨embedTree T₁, embedTree T₂, ?_, ?_, ?_, ?_⟩
    · simp only [embedTree, mapTree_shape, hsh]
    · simp only [embedTree, mapTree_shape, hhs]
    · rw [pad_evalU_embed, h1]
    · rw [pad_evalU_embed, h2]

end GenAutomaton

/-! ### Generic History-Alphabet Padding (`AlphaPad`) -/

structure TreeAut (Q Sym : Type) where
  leafU : Sym → Q
  leafM : Sym → Q
  intU : Q → Q → Sym → Q
  intM : Q → Q → Sym → Q
  out : Q → Bool

def autEvalU {Q Sym : Type} (A : TreeAut Q Sym) : Tree Sym → Q
  | .leaf x => A.leafU x
  | .node x l r => A.intU (autEvalU A l) (autEvalU A r) x

def autEvalM {Q Sym : Type} (A : TreeAut Q Sym) : Tree Sym → Path → Q
  | .leaf x, .here => A.leafM x
  | .leaf x, _ => A.leafU x
  | .node x l r, .here => A.intM (autEvalU A l) (autEvalU A r) x
  | .node x l r, .left p => A.intU (autEvalM A l p) (autEvalU A r) x
  | .node x l r, .right p => A.intU (autEvalU A l) (autEvalM A r p) x

def autAnsTable {Q Sym : Type} (A : TreeAut Q Sym) (T : Tree Sym) : Option Path → Bool
  | none => A.out (autEvalU A T)
  | some p => A.out (autEvalM A T p)

inductive AlphaSym (Sym : Type) (P : Nat) where
  | orig (x : Sym) : AlphaSym Sym P
  | dup (i : Fin P) : AlphaSym Sym P

def aProj {Sym : Type} {P : Nat} (x0 : Sym) : AlphaSym Sym P → Sym
  | .orig x => x
  | .dup _ => x0

def alphaPadAut {Q Sym : Type} {P : Nat} (A : TreeAut Q Sym) (x0 : Sym) :
    TreeAut Q (AlphaSym Sym P) where
  leafU x := A.leafU (aProj x0 x)
  leafM x := A.leafM (aProj x0 x)
  intU l r x := A.intU l r (aProj x0 x)
  intM l r x := A.intM l r (aProj x0 x)
  out := A.out

theorem alphaPad_evalU {Q Sym : Type} {P : Nat} (A : TreeAut Q Sym) (x0 : Sym)
    (T : Tree (AlphaSym Sym P)) :
    autEvalU (alphaPadAut A x0) T = autEvalU A (mapTree (aProj x0) T) := by
  induction T with
  | leaf _ => rfl
  | node x l r ihl ihr =>
    change A.intU (autEvalU (alphaPadAut A x0) l) (autEvalU (alphaPadAut A x0) r) (aProj x0 x) = _
    rw [ihl, ihr]; rfl

theorem alphaPad_evalM {Q Sym : Type} {P : Nat} (A : TreeAut Q Sym) (x0 : Sym)
    (T : Tree (AlphaSym Sym P)) (p : Path) :
    autEvalM (alphaPadAut A x0) T p = autEvalM A (mapTree (aProj x0) T) p := by
  induction T generalizing p with
  | leaf _ => cases p <;> rfl
  | node x l r ihl ihr =>
    cases p with
    | here =>
      change A.intM (autEvalU (alphaPadAut A x0) l) (autEvalU (alphaPadAut A x0) r) (aProj x0 x) = _
      rw [alphaPad_evalU, alphaPad_evalU]; rfl
    | left p' =>
      change A.intU (autEvalM (alphaPadAut A x0) l p') (autEvalU (alphaPadAut A x0) r) (aProj x0 x) = _
      rw [ihl, alphaPad_evalU]; rfl
    | right p' =>
      change A.intU (autEvalU (alphaPadAut A x0) l) (autEvalM (alphaPadAut A x0) r p') (aProj x0 x) = _
      rw [alphaPad_evalU, ihr]; rfl

private theorem aProj_orig_comp {Sym : Type} {P : Nat} (x0 : Sym) (T : Tree Sym) :
    mapTree (aProj x0) (mapTree (AlphaSym.orig (P := P)) T) = T := by
  induction T with
  | leaf _ => rfl
  | node x l r ihl ihr =>
    change Tree.node x (mapTree (aProj x0) (mapTree AlphaSym.orig l))
      (mapTree (aProj x0) (mapTree AlphaSym.orig r)) = _
    rw [ihl, ihr]

theorem alphaPad_ansTable_set_eq {Q Sym : Type} {P : Nat} (A : TreeAut Q Sym) (x0 : Sym)
    (sh : Shape) (f : Option Path → Bool) :
    (∃ T : Tree (AlphaSym Sym P), T.shape = sh ∧ autAnsTable (alphaPadAut A x0) T = f) ↔
    (∃ T : Tree Sym, T.shape = sh ∧ autAnsTable A T = f) := by
  constructor
  · rintro ⟨T, hsh, hf⟩
    refine ⟨mapTree (aProj x0) T, by rw [mapTree_shape, hsh], ?_⟩
    funext oq
    rw [← hf]
    cases oq with
    | none =>
      change A.out (autEvalU A (mapTree (aProj x0) T)) = A.out (autEvalU (alphaPadAut A x0) T)
      rw [alphaPad_evalU]
    | some p =>
      change A.out (autEvalM A (mapTree (aProj x0) T) p) = A.out (autEvalM (alphaPadAut A x0) T p)
      rw [alphaPad_evalM]
  · rintro ⟨T, hsh, hf⟩
    refine ⟨mapTree AlphaSym.orig T, by rw [mapTree_shape, hsh], ?_⟩
    funext oq
    rw [← hf]
    cases oq with
    | none =>
      change A.out (autEvalU (alphaPadAut A x0) (mapTree AlphaSym.orig T)) = A.out (autEvalU A T)
      rw [alphaPad_evalU, aProj_orig_comp]
    | some p =>
      change A.out (autEvalM (alphaPadAut A x0) (mapTree AlphaSym.orig T) p) = A.out (autEvalM A T p)
      rw [alphaPad_evalM, aProj_orig_comp]

theorem alphaPad_reach_le_preserved {Q Sym : Type} {P : Nat} (A : TreeAut Q Sym) (x0 : Sym)
    (c : Nat) (hreach : ∀ q : Q, ∃ T : Tree Sym, T.shape.size ≤ c ∧ autEvalU A T = q) :
    ∀ q : Q, ∃ T : Tree (AlphaSym Sym P), T.shape.size ≤ c ∧ autEvalU (alphaPadAut A x0) T = q := by
  intro q
  rcases hreach q with ⟨T, hsz, heq⟩
  exact ⟨mapTree AlphaSym.orig T, by rw [mapTree_shape]; exact hsz,
    by rw [alphaPad_evalU, aProj_orig_comp, heq]⟩

/-! ## Part 2: Bug B Counterexamples — `A_first1` and `A_ge1` (Θ(log N) exact space) -/

inductive F1State where
  | L | Z | O | Y | D
  deriving DecidableEq

def f1StepU (ql qr : F1State) (x : Bool) : F1State :=
  match ql, qr, x with
  | .L, .L, false => .Z
  | .L, .L, true => .O
  | .Z, .L, false => .Z
  | .Z, .L, true => .O
  | .O, .L, _ => .O
  | .Y, .L, _ => .Y
  | _, _, _ => .D

def f1StepM (ql qr : F1State) (x : Bool) : F1State :=
  match ql, qr, x with
  | .L, .L, true => .Y
  | .Z, .L, true => .Y
  | _, _, _ => .D

def ge1StepM (ql qr : F1State) (x : Bool) : F1State :=
  match ql, qr, x with
  | .L, .L, true => .Y
  | .Z, .L, true => .Y
  | .O, .L, _ => .Y
  | _, _, _ => .D

def f1Out (q : F1State) : Bool := q == .Y

def f1EvalU : Tree Bool → F1State
  | .leaf _ => .L
  | .node x l r => f1StepU (f1EvalU l) (f1EvalU r) x

def f1EvalM : Tree Bool → Path → F1State
  | .leaf _, _ => .D
  | .node x l r, .here => f1StepM (f1EvalU l) (f1EvalU r) x
  | .node x l r, .left p => f1StepU (f1EvalM l p) (f1EvalU r) x
  | .node x l r, .right p => f1StepU (f1EvalU l) (f1EvalM r p) x

def ge1EvalM : Tree Bool → Path → F1State
  | .leaf _, _ => .D
  | .node x l r, .here => ge1StepM (f1EvalU l) (f1EvalU r) x
  | .node x l r, .left p => f1StepU (ge1EvalM l p) (f1EvalU r) x
  | .node x l r, .right p => f1StepU (f1EvalU l) (ge1EvalM r p) x

def f1AnsTable (T : Tree Bool) : Option Path → Bool
  | none => f1Out (f1EvalU T)
  | some p => f1Out (f1EvalM T p)

def ge1AnsTable (T : Tree Bool) : Option Path → Bool
  | none => f1Out (f1EvalU T)
  | some p => f1Out (ge1EvalM T p)

def allFalseTable : Option Path → Bool := fun _ => false

def unitSpineTable (k : Nat) : Option Path → Bool :=
  fun op => op == some (spinePath k)

def prefixSpineTable (k : Nat) : Option Path → Bool
  | none => false
  | some p => (List.range (k + 1)).any (fun i => p == spinePath i)

private theorem f1StepU_ne_L (ql qr : F1State) (x : Bool) : f1StepU ql qr x ≠ .L := by
  cases ql <;> cases qr <;> cases x <;> decide

private theorem f1StepU_ne_Y_of_ne_Y (ql qr : F1State) (x : Bool) (hl : ql ≠ .Y) :
    f1StepU ql qr x ≠ .Y := by
  cases ql <;> cases qr <;> cases x <;> simp_all [f1StepU]

private theorem f1StepU_right_ne_Y (ql qr : F1State) (x : Bool)
    (hr : qr = .Y ∨ qr = .D) : f1StepU ql qr x ≠ .Y := by
  rcases hr with rfl | rfl <;> cases ql <;> cases x <;> decide

private theorem f1StepU_right_eq_D (ql qr : F1State) (x : Bool)
    (hr : qr = .Y ∨ qr = .D) : f1StepU ql qr x = .D := by
  rcases hr with rfl | rfl <;> cases ql <;> cases x <;> rfl

theorem f1_evalU_eq_L_iff (T : Tree Bool) : f1EvalU T = .L ↔ ∃ x, T = .leaf x := by
  constructor
  · intro h
    cases T with
    | leaf x => exact ⟨x, rfl⟩
    | node x l r => exact False.elim (f1StepU_ne_L _ _ x h)
  · rintro ⟨x, rfl⟩; rfl

theorem f1_evalU_ne_Y (T : Tree Bool) : f1EvalU T ≠ .Y := by
  induction T with
  | leaf _ => simp [f1EvalU]
  | node x l r ihl _ => exact f1StepU_ne_Y_of_ne_Y _ _ x ihl

theorem f1_evalM_Y_or_D (T : Tree Bool) (p : Path) :
    f1EvalM T p = .Y ∨ f1EvalM T p = .D := by
  induction T generalizing p with
  | leaf _ => right; rfl
  | node x l r ihl ihr =>
    cases p with
    | here =>
      simp only [f1EvalM]
      cases f1EvalU l <;> cases f1EvalU r <;> cases x <;> simp [f1StepM]
    | left p' =>
      simp only [f1EvalM]
      rcases ihl p' with h | h <;> rw [h] <;> cases f1EvalU r <;> cases x <;> simp [f1StepU]
    | right p' =>
      simp only [f1EvalM]
      right
      exact f1StepU_right_eq_D _ _ x (ihr p')

theorem ge1_evalM_Y_or_D (T : Tree Bool) (p : Path) :
    ge1EvalM T p = .Y ∨ ge1EvalM T p = .D := by
  induction T generalizing p with
  | leaf _ => right; rfl
  | node x l r ihl ihr =>
    cases p with
    | here =>
      simp only [ge1EvalM]
      cases f1EvalU l <;> cases f1EvalU r <;> cases x <;> simp [ge1StepM]
    | left p' =>
      simp only [ge1EvalM]
      rcases ihl p' with h | h <;> rw [h] <;> cases f1EvalU r <;> cases x <;> simp [f1StepU]
    | right p' =>
      simp only [ge1EvalM]
      right
      exact f1StepU_right_eq_D _ _ x (ihr p')

private theorem f1StepM_eq_Y_iff (ql qr : F1State) (x : Bool) :
    f1StepM ql qr x = .Y ↔ (ql = .L ∨ ql = .Z) ∧ qr = .L ∧ x = true := by
  cases ql <;> cases qr <;> cases x <;> simp [f1StepM]

private theorem ge1StepM_eq_Y_iff (ql qr : F1State) (x : Bool) :
    ge1StepM ql qr x = .Y ↔
      ((ql = .L ∨ ql = .Z) ∧ qr = .L ∧ x = true) ∨ (ql = .O ∧ qr = .L) := by
  cases ql <;> cases qr <;> cases x <;> simp [ge1StepM]

private theorem f1StepU_Y_or_D_eq_Y_iff (ql qr : F1State) (x : Bool)
    (hl : ql = .Y ∨ ql = .D) :
    f1StepU ql qr x = .Y ↔ ql = .Y ∧ qr = .L := by
  rcases hl with rfl | rfl <;> cases qr <;> cases x <;> simp [f1StepU]

theorem f1_evalM_eq_Y_props (T : Tree Bool) (p : Path) (h : f1EvalM T p = .Y) :
    (∃ k < leftDepth T.shape, p = spinePath k) ∧ f1EvalU T = .O := by
  induction T generalizing p with
  | leaf _ => simp [f1EvalM] at h
  | node x l r ihl _ =>
    cases p with
    | here =>
      simp only [f1EvalM, f1StepM_eq_Y_iff] at h
      rcases h with ⟨hL | hZ, hr, hx⟩
      · exact ⟨⟨0, by simp [Tree.shape, leftDepth], rfl⟩, by simp [f1EvalU, hL, hr, hx, f1StepU]⟩
      · exact ⟨⟨0, by simp [Tree.shape, leftDepth], rfl⟩, by simp [f1EvalU, hZ, hr, hx, f1StepU]⟩
    | left p' =>
      simp only [f1EvalM] at h
      have ⟨hY, hr⟩ := (f1StepU_Y_or_D_eq_Y_iff _ _ x (f1_evalM_Y_or_D l p')).mp h
      obtain ⟨⟨k, hk, hp⟩, hO⟩ := ihl p' hY
      exact ⟨⟨k + 1, by simp [Tree.shape, leftDepth]; omega, by simp [spinePath, hp]⟩,
        by simp [f1EvalU, hO, hr, f1StepU]⟩
    | right p' =>
      simp only [f1EvalM] at h
      exact False.elim (f1StepU_right_ne_Y _ _ x (f1_evalM_Y_or_D r p') h)

theorem f1_evalM_unique_Y (T : Tree Bool) (p₁ p₂ : Path)
    (h1 : f1EvalM T p₁ = .Y) (h2 : f1EvalM T p₂ = .Y) : p₁ = p₂ := by
  induction T generalizing p₁ p₂ with
  | leaf _ => simp [f1EvalM] at h1
  | node x l r ihl _ =>
    cases p₁ with
    | here =>
      cases p₂ with
      | here => rfl
      | left q₂ =>
        simp only [f1EvalM, f1StepM_eq_Y_iff] at h1
        simp only [f1EvalM] at h2
        have ⟨hY₂, _⟩ := (f1StepU_Y_or_D_eq_Y_iff _ _ x (f1_evalM_Y_or_D l q₂)).mp h2
        have hO := (f1_evalM_eq_Y_props l q₂ hY₂).2
        rcases h1.1 with hL | hZ <;> rw [hO] at * <;> cases ‹_ = _›
      | right q₂ =>
        simp only [f1EvalM] at h2
        exact False.elim (f1StepU_right_ne_Y _ _ x (f1_evalM_Y_or_D r q₂) h2)
    | left q₁ =>
      cases p₂ with
      | here =>
        simp only [f1EvalM, f1StepM_eq_Y_iff] at h2
        simp only [f1EvalM] at h1
        have ⟨hY₁, _⟩ := (f1StepU_Y_or_D_eq_Y_iff _ _ x (f1_evalM_Y_or_D l q₁)).mp h1
        have hO := (f1_evalM_eq_Y_props l q₁ hY₁).2
        rcases h2.1 with hL | hZ <;> rw [hO] at * <;> cases ‹_ = _›
      | left q₂ =>
        simp only [f1EvalM] at h1 h2
        have hY₁ := ((f1StepU_Y_or_D_eq_Y_iff _ _ x (f1_evalM_Y_or_D l q₁)).mp h1).1
        have hY₂ := ((f1StepU_Y_or_D_eq_Y_iff _ _ x (f1_evalM_Y_or_D l q₂)).mp h2).1
        exact congrArg Path.left (ihl q₁ q₂ hY₁ hY₂)
      | right q₂ =>
        simp only [f1EvalM] at h2
        exact False.elim (f1StepU_right_ne_Y _ _ x (f1_evalM_Y_or_D r q₂) h2)
    | right q₁ =>
      simp only [f1EvalM] at h1
      exact False.elim (f1StepU_right_ne_Y _ _ x (f1_evalM_Y_or_D r q₁) h1)

def f1TableList (S : Shape) : List (Option Path → Bool) :=
  allFalseTable :: (List.range (leftDepth S)).map unitSpineTable

theorem f1TableList_length (S : Shape) : (f1TableList S).length = leftDepth S + 1 := by
  simp [f1TableList]

theorem f1_ansTable_in_list (S : Shape) (T : Tree Bool) (hsh : T.shape = S) :
    f1AnsTable T ∈ f1TableList S := by
  by_cases hex : ∃ p, f1EvalM T p = .Y
  · rcases hex with ⟨p₀, hp₀⟩
    obtain ⟨⟨k, hk, hpeq⟩, _⟩ := f1_evalM_eq_Y_props T p₀ hp₀
    have htab : f1AnsTable T = unitSpineTable k := by
      funext oq
      cases oq with
      | none =>
        change (f1EvalU T == .Y) = false
        simp [f1_evalU_ne_Y T]
      | some p =>
        change (f1EvalM T p == .Y) = (p == spinePath k)
        apply Bool.eq_iff_iff.mpr
        simp only [beq_iff_eq]
        constructor
        · intro hY
          have heq := f1_evalM_unique_Y T p p₀ hY hp₀
          exact heq.trans hpeq
        · intro he
          rw [he, ← hpeq]; exact hp₀
    rw [htab, f1TableList]
    refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨k, ?_, rfl⟩)
    rw [← hsh]; exact List.mem_range.mpr hk
  · have htab : f1AnsTable T = allFalseTable := by
      funext oq
      cases oq with
      | none =>
        simp only [f1AnsTable, allFalseTable, f1Out, beq_eq_false_iff_ne]
        exact f1_evalU_ne_Y T
      | some p =>
        simp only [f1AnsTable, allFalseTable, f1Out, beq_eq_false_iff_ne]
        intro hY; exact hex ⟨p, hY⟩
    rw [htab, f1TableList]
    exact List.mem_cons_self

/-! ### `A_ge1` upper bound: at most `leftDepth(S) + 1` prefix tables on EVERY skeleton -/

theorem ge1_evalM_eq_Y_props (T : Tree Bool) (p : Path) (h : ge1EvalM T p = .Y) :
    (∃ k < leftDepth T.shape, p = spinePath k) ∧ f1EvalU T = .O := by
  induction T generalizing p with
  | leaf _ => simp [ge1EvalM] at h
  | node x l r ihl _ =>
    cases p with
    | here =>
      simp only [ge1EvalM, ge1StepM_eq_Y_iff] at h
      rcases h with ⟨hL | hZ, hr, hx⟩ | ⟨hO, hr⟩
      · exact ⟨⟨0, by simp [Tree.shape, leftDepth], rfl⟩, by simp [f1EvalU, hL, hr, hx, f1StepU]⟩
      · exact ⟨⟨0, by simp [Tree.shape, leftDepth], rfl⟩, by simp [f1EvalU, hZ, hr, hx, f1StepU]⟩
      · exact ⟨⟨0, by simp [Tree.shape, leftDepth], rfl⟩, by simp [f1EvalU, hO, hr, f1StepU]⟩
    | left p' =>
      simp only [ge1EvalM] at h
      have ⟨hY, hr⟩ := (f1StepU_Y_or_D_eq_Y_iff _ _ x (ge1_evalM_Y_or_D l p')).mp h
      obtain ⟨⟨k, hk, hp⟩, hO⟩ := ihl p' hY
      exact ⟨⟨k + 1, by simp [Tree.shape, leftDepth]; omega, by simp [spinePath, hp]⟩,
        by simp [f1EvalU, hO, hr, f1StepU]⟩
    | right p' =>
      simp only [ge1EvalM] at h
      exact False.elim (f1StepU_right_ne_Y _ _ x (ge1_evalM_Y_or_D r p') h)

theorem ge1_evalM_downward (T : Tree Bool) (k : Nat) (h : ge1EvalM T (spinePath (k + 1)) = .Y) :
    ge1EvalM T (spinePath k) = .Y := by
  induction T generalizing k with
  | leaf _ => simp [ge1EvalM] at h
  | node x l r ihl _ =>
    simp only [spinePath, ge1EvalM] at h
    have ⟨hY, hr⟩ := (f1StepU_Y_or_D_eq_Y_iff _ _ x (ge1_evalM_Y_or_D l (spinePath k))).mp h
    cases k with
    | zero =>
      have hO := (ge1_evalM_eq_Y_props l (spinePath 0) hY).2
      simp [spinePath, ge1EvalM, hO, hr, ge1StepM]
    | succ k' =>
      have hprev := ihl k' hY
      simp [spinePath, ge1EvalM, hprev, hr, f1StepU]

theorem ge1_evalM_downward_le (T : Tree Bool) {i k : Nat} (hle : i ≤ k)
    (h : ge1EvalM T (spinePath k) = .Y) : ge1EvalM T (spinePath i) = .Y := by
  suffices aux : ∀ d, ge1EvalM T (spinePath (i + d)) = .Y → ge1EvalM T (spinePath i) = .Y by
    have : i + (k - i) = k := by omega
    rw [← this] at h
    exact aux (k - i) h
  intro d
  induction d with
  | zero => intro hh; exact hh
  | succ d ih =>
    intro hh
    exact ih (ge1_evalM_downward T (i + d) hh)

private theorem range_any_spine_iff (k : Nat) (p : Path) :
    (List.range (k + 1)).any (fun i => p == spinePath i) = true ↔
      ∃ i ≤ k, p = spinePath i := by
  constructor
  · intro h
    rw [List.any_eq_true] at h
    rcases h with ⟨i, hi, heq⟩
    simp only [List.mem_range] at hi
    simp only [beq_iff_eq] at heq
    exact ⟨i, by omega, heq⟩
  · rintro ⟨i, hi, rfl⟩
    rw [List.any_eq_true]
    exact ⟨i, List.mem_range.mpr (by omega), by simp⟩

def ge1TableList (S : Shape) : List (Option Path → Bool) :=
  allFalseTable :: (List.range (leftDepth S)).map prefixSpineTable

theorem ge1TableList_length (S : Shape) : (ge1TableList S).length = leftDepth S + 1 := by
  simp [ge1TableList]

private theorem exists_max_spine_Y (T : Tree Bool) :
    ∀ bound, (∀ k, ge1EvalM T (spinePath k) = .Y → k ≤ bound) →
    (∃ k, ge1EvalM T (spinePath k) = .Y) →
    ∃ k₀, k₀ ≤ bound ∧ ge1EvalM T (spinePath k₀) = .Y ∧
      ∀ k, ge1EvalM T (spinePath k) = .Y → k ≤ k₀ := by
  intro bound
  induction bound with
  | zero =>
    intro hbd ⟨k, hk⟩
    have := hbd k hk
    have hk0 : k = 0 := by omega
    subst hk0
    exact ⟨0, Nat.le_refl 0, hk, hbd⟩
  | succ b ih =>
    intro hbd hex
    by_cases htop : ge1EvalM T (spinePath (b + 1)) = .Y
    · exact ⟨b + 1, Nat.le_refl _, htop, hbd⟩
    · obtain ⟨k₀, hk₀_le, hk₀_Y, hk₀_max⟩ := ih (by
        intro k hk
        have := hbd k hk
        by_cases he : k = b + 1
        · subst he; exact False.elim (htop hk)
        · omega) hex
      exact ⟨k₀, by omega, hk₀_Y, hk₀_max⟩

theorem ge1_ansTable_in_list (S : Shape) (T : Tree Bool) (hsh : T.shape = S) :
    ge1AnsTable T ∈ ge1TableList S := by
  by_cases hex : ∃ p, ge1EvalM T p = .Y
  · have hsp : ∃ k, ge1EvalM T (spinePath k) = .Y := by
      rcases hex with ⟨p, hp⟩
      obtain ⟨⟨k, _, hpeq⟩, _⟩ := ge1_evalM_eq_Y_props T p hp
      exact ⟨k, hpeq ▸ hp⟩
    have hbd : ∀ k, ge1EvalM T (spinePath k) = .Y → k ≤ leftDepth S - 1 := by
      intro k hk
      obtain ⟨⟨k', hk', heq⟩, _⟩ := ge1_evalM_eq_Y_props T (spinePath k) hk
      have := spinePath_inj heq
      rw [hsh] at hk'; omega
    obtain ⟨k₀, hk₀_le, hk₀_Y, hk₀_max⟩ := exists_max_spine_Y T (leftDepth S - 1) hbd hsp
    have hk₀_lt : k₀ < leftDepth S := by
      obtain ⟨⟨k', hk', heq⟩, _⟩ := ge1_evalM_eq_Y_props T (spinePath k₀) hk₀_Y
      have := spinePath_inj heq; subst this; rw [← hsh]; exact hk'
    have htab : ge1AnsTable T = prefixSpineTable k₀ := by
      funext oq
      cases oq with
      | none =>
        simp only [ge1AnsTable, prefixSpineTable, f1Out, beq_eq_false_iff_ne]
        exact f1_evalU_ne_Y T
      | some p =>
        simp only [ge1AnsTable, prefixSpineTable, f1Out]
        apply Bool.eq_iff_iff.mpr
        rw [beq_iff_eq, range_any_spine_iff]
        constructor
        · intro hY
          obtain ⟨⟨k, _, hpeq⟩, _⟩ := ge1_evalM_eq_Y_props T p hY
          exact ⟨k, hk₀_max k (hpeq ▸ hY), hpeq⟩
        · rintro ⟨i, hi, rfl⟩
          exact ge1_evalM_downward_le T hi hk₀_Y
    rw [htab, ge1TableList]
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨k₀, List.mem_range.mpr hk₀_lt, rfl⟩)
  · have htab : ge1AnsTable T = allFalseTable := by
      funext oq
      cases oq with
      | none =>
        simp only [ge1AnsTable, allFalseTable, f1Out, beq_eq_false_iff_ne]
        exact f1_evalU_ne_Y T
      | some p =>
        simp only [ge1AnsTable, allFalseTable, f1Out, beq_eq_false_iff_ne]
        intro hY; exact hex ⟨p, hY⟩
    rw [htab, ge1TableList]
    exact List.mem_cons_self

/-! ### Exact Lower Bound: `m + 1` pairwise distinct tables on `leftComb m` (`HS = 1`) -/

def allFalseComb : Nat → Tree Bool
  | 0 => .leaf false
  | m + 1 => .node false (allFalseComb m) (.leaf false)

theorem allFalseComb_shape (m : Nat) : (allFalseComb m).shape = leftComb m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [allFalseComb, Tree.shape, leftComb, ih]

theorem allFalseComb_evalU (m : Nat) :
    f1EvalU (allFalseComb m) = if m = 0 then .L else .Z := by
  induction m with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ m' =>
      change f1StepU (f1EvalU (allFalseComb (m' + 1))) .L false = .Z
      have hi : f1EvalU (allFalseComb (m' + 1)) = .Z := by simpa using ih
      rw [hi]; rfl

theorem allFalseComb_f1EvalM (m : Nat) (p : Path) : f1EvalM (allFalseComb m) p = .D := by
  induction m generalizing p with
  | zero => rfl
  | succ m ih =>
    cases p with
    | here =>
      simp only [allFalseComb, f1EvalM, allFalseComb_evalU]
      cases m <;> rfl
    | left p' =>
      simp only [allFalseComb, f1EvalM, ih p']; rfl
    | right _ =>
      simp only [allFalseComb, f1EvalM]
      exact f1StepU_right_eq_D _ _ false (Or.inr rfl)

theorem allFalseComb_ge1EvalM (m : Nat) (p : Path) : ge1EvalM (allFalseComb m) p = .D := by
  induction m generalizing p with
  | zero => rfl
  | succ m ih =>
    cases p with
    | here =>
      simp only [allFalseComb, ge1EvalM, allFalseComb_evalU]
      cases m <;> rfl
    | left p' =>
      simp only [allFalseComb, ge1EvalM, ih p']; rfl
    | right _ =>
      simp only [allFalseComb, ge1EvalM]
      exact f1StepU_right_eq_D _ _ false (Or.inr rfl)

/-- Tree on `leftComb m` with a single `true` at `spinePath j` (for `j < m`),
    or all `false` (for `j ≥ m`). -/
def f1WitnessTree : Nat → Nat → Tree Bool
  | 0, _ => .leaf false
  | m + 1, 0 => .node true (allFalseComb m) (.leaf false)
  | m + 1, j + 1 => .node false (f1WitnessTree m j) (.leaf false)

theorem f1WitnessTree_shape (m j : Nat) : (f1WitnessTree m j).shape = leftComb m := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih =>
    cases j with
    | zero => simp [f1WitnessTree, Tree.shape, allFalseComb_shape, leftComb]
    | succ j' => simp [f1WitnessTree, Tree.shape, ih j', leftComb]

theorem f1WitnessTree_evalU_of_lt {m j : Nat} (h : j < m) :
    f1EvalU (f1WitnessTree m j) = .O := by
  induction m generalizing j with
  | zero => omega
  | succ m ih =>
    cases j with
    | zero =>
      simp only [f1WitnessTree, f1EvalU, allFalseComb_evalU]
      cases m <;> rfl
    | succ j' =>
      change f1StepU (f1EvalU (f1WitnessTree m j')) .L false = .O
      rw [ih (by omega)]; rfl

theorem f1WitnessTree_f1_at_target {m j : Nat} (h : j < m) :
    f1EvalM (f1WitnessTree m j) (spinePath j) = .Y := by
  induction m generalizing j with
  | zero => omega
  | succ m ih =>
    cases j with
    | zero =>
      simp only [f1WitnessTree, spinePath, f1EvalM, allFalseComb_evalU]
      cases m <;> rfl
    | succ j' =>
      change f1StepU (f1EvalM (f1WitnessTree m j') (spinePath j')) .L false = .Y
      rw [ih (by omega)]; rfl

theorem f1WitnessTree_ge1_at_target {m j : Nat} (h : j < m) :
    ge1EvalM (f1WitnessTree m j) (spinePath j) = .Y := by
  induction m generalizing j with
  | zero => omega
  | succ m ih =>
    cases j with
    | zero =>
      simp only [f1WitnessTree, spinePath, ge1EvalM, allFalseComb_evalU]
      cases m <;> rfl
    | succ j' =>
      change f1StepU (ge1EvalM (f1WitnessTree m j') (spinePath j')) .L false = .Y
      rw [ih (by omega)]; rfl

theorem f1WitnessTree_ge1_above_D {m j : Nat} (h : j < m) :
    ge1EvalM (f1WitnessTree m j) (spinePath (j + 1)) = .D := by
  induction m generalizing j with
  | zero => omega
  | succ m ih =>
    cases j with
    | zero =>
      simp only [f1WitnessTree, spinePath, ge1EvalM, allFalseComb_ge1EvalM]; rfl
    | succ j' =>
      change f1StepU (ge1EvalM (f1WitnessTree m j') (spinePath (j' + 1))) .L false = .D
      rw [ih (by omega)]; rfl

theorem f1WitnessTree_eq_allFalse (m : Nat) : f1WitnessTree m m = allFalseComb m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [f1WitnessTree, allFalseComb, ih]

theorem f1_witness_table_lt {m j : Nat} (h : j < m) :
    f1AnsTable (f1WitnessTree m j) = unitSpineTable j := by
  have ht := f1WitnessTree_f1_at_target h
  funext oq
  cases oq with
  | none =>
    change (f1EvalU (f1WitnessTree m j) == .Y) = false
    simp [f1_evalU_ne_Y (f1WitnessTree m j)]
  | some p =>
    change (f1EvalM (f1WitnessTree m j) p == .Y) = (p == spinePath j)
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    constructor
    · intro hY
      exact f1_evalM_unique_Y _ p (spinePath j) hY ht
    · intro he
      rw [he]; exact ht

theorem f1_witness_table_eq (m : Nat) :
    f1AnsTable (f1WitnessTree m m) = allFalseTable := by
  rw [f1WitnessTree_eq_allFalse]
  funext oq
  cases oq with
  | none =>
    simp only [f1AnsTable, allFalseTable, f1Out, beq_eq_false_iff_ne]
    exact f1_evalU_ne_Y _
  | some p =>
    simp only [f1AnsTable, allFalseTable, f1Out, allFalseComb_f1EvalM]; rfl

theorem f1_leftComb_exact_lower (m : Nat) :
    (∀ j : Fin (m + 1), (f1WitnessTree m j.val).shape = leftComb m) ∧
    (∀ j₁ j₂ : Fin (m + 1), j₁ ≠ j₂ →
      f1AnsTable (f1WitnessTree m j₁.val) ≠ f1AnsTable (f1WitnessTree m j₂.val)) := by
  refine ⟨fun j => f1WitnessTree_shape m j.val, ?_⟩
  intro j₁ j₂ hne heq
  have hval := congrFun heq
  by_cases h1 : j₁.val < m <;> by_cases h2 : j₂.val < m
  · rw [f1_witness_table_lt h1, f1_witness_table_lt h2] at heq
    have := congrFun heq (some (spinePath j₁.val))
    simp only [unitSpineTable, beq_self_eq_true, Bool.true_eq, beq_iff_eq] at this
    exact hne (Fin.ext (spinePath_inj (Option.some.inj this)))
  · have h2eq : j₂.val = m := by omega
    rw [f1_witness_table_lt h1, h2eq, f1_witness_table_eq] at heq
    have := congrFun heq (some (spinePath j₁.val))
    simp [unitSpineTable, allFalseTable] at this
  · have h1eq : j₁.val = m := by omega
    rw [h1eq, f1_witness_table_eq, f1_witness_table_lt h2] at heq
    have := congrFun heq (some (spinePath j₂.val))
    simp [unitSpineTable, allFalseTable] at this
  · have : j₁.val = j₂.val := by omega
    exact hne (Fin.ext this)

theorem ge1_witness_table_lt {m j : Nat} (h : j < m) :
    ge1AnsTable (f1WitnessTree m j) = prefixSpineTable j := by
  have ht := f1WitnessTree_ge1_at_target h
  have ha := f1WitnessTree_ge1_above_D h
  funext oq
  cases oq with
  | none =>
    simp only [ge1AnsTable, prefixSpineTable, f1Out, beq_eq_false_iff_ne]
    exact f1_evalU_ne_Y _
  | some p =>
    simp only [ge1AnsTable, prefixSpineTable, f1Out]
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, range_any_spine_iff]
    constructor
    · intro hY
      obtain ⟨⟨k, _, hpeq⟩, _⟩ := ge1_evalM_eq_Y_props _ p hY
      by_cases hle : k ≤ j
      · exact ⟨k, hle, hpeq⟩
      · have hsucc := ge1_evalM_downward_le (f1WitnessTree m j) (show j + 1 ≤ k by omega) (hpeq ▸ hY)
        rw [ha] at hsucc; cases hsucc
    · rintro ⟨i, hi, rfl⟩
      exact ge1_evalM_downward_le _ hi ht

theorem ge1_witness_table_eq (m : Nat) :
    ge1AnsTable (f1WitnessTree m m) = allFalseTable := by
  rw [f1WitnessTree_eq_allFalse]
  funext oq
  cases oq with
  | none =>
    simp only [ge1AnsTable, allFalseTable, f1Out, beq_eq_false_iff_ne]
    exact f1_evalU_ne_Y _
  | some p =>
    simp only [ge1AnsTable, allFalseTable, f1Out, allFalseComb_ge1EvalM]; rfl

theorem ge1_leftComb_exact_lower (m : Nat) :
    (∀ j : Fin (m + 1), (f1WitnessTree m j.val).shape = leftComb m) ∧
    (∀ j₁ j₂ : Fin (m + 1), j₁ ≠ j₂ →
      ge1AnsTable (f1WitnessTree m j₁.val) ≠ ge1AnsTable (f1WitnessTree m j₂.val)) := by
  refine ⟨fun j => f1WitnessTree_shape m j.val, ?_⟩
  intro j₁ j₂ hne heq
  have eval_at_spine : ∀ j k, k ≤ j → prefixSpineTable j (some (spinePath k)) = true := by
    intro j k hk
    simp only [prefixSpineTable]
    exact (range_any_spine_iff j (spinePath k)).mpr ⟨k, hk, rfl⟩
  have eval_at_above : ∀ j k, j < k → prefixSpineTable j (some (spinePath k)) = false := by
    intro j k hlt
    simp only [prefixSpineTable, Bool.eq_false_iff, ne_eq, range_any_spine_iff]
    rintro ⟨i, hi, hs⟩
    have := spinePath_inj hs; omega
  by_cases h1 : j₁.val < m <;> by_cases h2 : j₂.val < m
  · rw [ge1_witness_table_lt h1, ge1_witness_table_lt h2] at heq
    by_cases hlt : j₁.val < j₂.val
    · have := congrFun heq (some (spinePath j₂.val))
      rw [eval_at_above j₁.val j₂.val hlt, eval_at_spine j₂.val j₂.val (Nat.le_refl _)] at this
      cases this
    · have hgt : j₂.val < j₁.val := by
        have : j₁.val ≠ j₂.val := fun e => hne (Fin.ext e); omega
      have := congrFun heq (some (spinePath j₁.val))
      rw [eval_at_spine j₁.val j₁.val (Nat.le_refl _), eval_at_above j₂.val j₁.val hgt] at this
      cases this
  · have h2eq : j₂.val = m := by omega
    rw [ge1_witness_table_lt h1, h2eq, ge1_witness_table_eq] at heq
    have := congrFun heq (some (spinePath j₁.val))
    rw [eval_at_spine j₁.val j₁.val (Nat.le_refl _)] at this
    cases this
  · have h1eq : j₁.val = m := by omega
    rw [h1eq, ge1_witness_table_eq, ge1_witness_table_lt h2] at heq
    have := congrFun heq (some (spinePath j₂.val))
    rw [eval_at_spine j₂.val j₂.val (Nat.le_refl _)] at this
    cases this
  · have : j₁.val = j₂.val := by omega
    exact hne (Fin.ext this)

/-! ## Part 3: Bug C Fix — Pure FL `(t, g)`-Copy Strict Layering & Padded HS Bound -/

inductive F2Gate (n : Nat) where
  | const0 : F2Gate n
  | const1 : F2Gate n
  | posIn (i : Fin n) : F2Gate n
  | notG (u : Nat) : F2Gate n
  | andG (u v : Nat) : F2Gate n
  | orG (u v : Nat) : F2Gate n
  deriving DecidableEq

structure F2Circ (n : Nat) where
  gates : List (F2Gate n)

def F2Acyclic {n : Nat} (C : F2Circ n) : Prop :=
  ∀ g, g < C.gates.length →
    match C.gates[g]? with
    | some (.notG u) => u < g
    | some (.andG u v) => u < g ∧ v < g
    | some (.orG u v) => u < g ∧ v < g
    | _ => True

private theorem getElem?_some_lt {α : Type} {l : List α} {i : Nat} {a : α}
    (h : l[i]? = some a) : i < l.length := by
  induction l generalizing i with
  | nil => simp at h
  | cons _ _ ih =>
    cases i with
    | zero => simp
    | succ i' =>
      simp only [List.getElem?_cons_succ] at h
      simp only [List.length_cons]
      have := ih h; omega

def f2EvalAux {n : Nat} (C : F2Circ n) (x : Fin n → Bool) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, g =>
    match C.gates[g]? with
    | some .const0 => false
    | some .const1 => true
    | some (.posIn i) => x i
    | some (.notG u) => !(f2EvalAux C x fuel u)
    | some (.andG u v) => f2EvalAux C x fuel u && f2EvalAux C x fuel v
    | some (.orG u v) => f2EvalAux C x fuel u || f2EvalAux C x fuel v
    | none => false

def f2Eval {n : Nat} (C : F2Circ n) (x : Fin n → Bool) (g : Nat) : Bool :=
  f2EvalAux C x (g + 1) g

theorem f2EvalAux_irrel {n : Nat} (C : F2Circ n) (x : Fin n → Bool) (hacyc : F2Acyclic C) :
    ∀ f₁ f₂ g, g < C.gates.length → g < f₁ → g < f₂ →
      f2EvalAux C x f₁ g = f2EvalAux C x f₂ g := by
  intro f₁
  induction f₁ with
  | zero => intro _ _ _ hf1; omega
  | succ f₁ ih =>
    intro f₂ g hg hf1 hf2
    cases f₂ with
    | zero => omega
    | succ f₂ =>
      have ha := hacyc g hg
      simp only [f2EvalAux]
      cases hget : C.gates[g]? with
      | none => rfl
      | some gate =>
        rw [hget] at ha
        cases gate with
        | const0 => rfl
        | const1 => rfl
        | posIn _ => rfl
        | notG u =>
          dsimp only at ha
          change (!f2EvalAux C x f₁ u) = (!f2EvalAux C x f₂ u)
          rw [ih f₂ u (by omega) (by omega) (by omega)]
        | andG u v =>
          dsimp only at ha
          change (f2EvalAux C x f₁ u && f2EvalAux C x f₁ v) = (f2EvalAux C x f₂ u && f2EvalAux C x f₂ v)
          rw [ih f₂ u (by omega) (by omega) (by omega), ih f₂ v (by omega) (by omega) (by omega)]
        | orG u v =>
          dsimp only at ha
          change (f2EvalAux C x f₁ u || f2EvalAux C x f₁ v) = (f2EvalAux C x f₂ u || f2EvalAux C x f₂ v)
          rw [ih f₂ u (by omega) (by omega) (by omega), ih f₂ v (by omega) (by omega) (by omega)]

def f2DepthAux {n : Nat} (C : F2Circ n) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, g =>
    match C.gates[g]? with
    | some (.notG u) => f2DepthAux C fuel u + 1
    | some (.andG u v) => max (f2DepthAux C fuel u) (f2DepthAux C fuel v) + 1
    | some (.orG u v) => max (f2DepthAux C fuel u) (f2DepthAux C fuel v) + 1
    | _ => 0

def f2Depth {n : Nat} (C : F2Circ n) (g : Nat) : Nat :=
  f2DepthAux C (g + 1) g

theorem f2DepthAux_irrel {n : Nat} (C : F2Circ n) (hacyc : F2Acyclic C) :
    ∀ f₁ f₂ g, g < C.gates.length → g < f₁ → g < f₂ →
      f2DepthAux C f₁ g = f2DepthAux C f₂ g := by
  intro f₁
  induction f₁ with
  | zero => intro _ _ _ hf1; omega
  | succ f₁ ih =>
    intro f₂ g hg hf1 hf2
    cases f₂ with
    | zero => omega
    | succ f₂ =>
      have ha := hacyc g hg
      simp only [f2DepthAux]
      cases hget : C.gates[g]? with
      | none => rfl
      | some gate =>
        rw [hget] at ha
        cases gate with
        | const0 => rfl
        | const1 => rfl
        | posIn _ => rfl
        | notG u =>
          dsimp only at ha
          change f2DepthAux C f₁ u + 1 = f2DepthAux C f₂ u + 1
          rw [ih f₂ u (by omega) (by omega) (by omega)]
        | andG u v =>
          dsimp only at ha
          change max (f2DepthAux C f₁ u) (f2DepthAux C f₁ v) + 1 =
            max (f2DepthAux C f₂ u) (f2DepthAux C f₂ v) + 1
          rw [ih f₂ u (by omega) (by omega) (by omega), ih f₂ v (by omega) (by omega) (by omega)]
        | orG u v =>
          dsimp only at ha
          change max (f2DepthAux C f₁ u) (f2DepthAux C f₁ v) + 1 =
            max (f2DepthAux C f₂ u) (f2DepthAux C f₂ v) + 1
          rw [ih f₂ u (by omega) (by omega) (by omega), ih f₂ v (by omega) (by omega) (by omega)]

/-- Pure FL (t, g)-copy strict layering semantics: layer t holds a copy of every gate g,
    referencing only layer t - 1, without ever computing gate depths. -/
def copyLayerEval {n : Nat} (C : F2Circ n) (x : Fin n → Bool) : Nat → Nat → Bool
  | 0, g =>
    match C.gates[g]? with
    | some .const1 => true
    | some (.posIn i) => x i
    | _ => false
  | t + 1, g =>
    match C.gates[g]? with
    | some .const0 => copyLayerEval C x t g
    | some .const1 => copyLayerEval C x t g
    | some (.posIn _) => copyLayerEval C x t g
    | some (.notG u) => !(copyLayerEval C x t u)
    | some (.andG u v) => copyLayerEval C x t u && copyLayerEval C x t v
    | some (.orG u v) => copyLayerEval C x t u || copyLayerEval C x t v
    | none => false

theorem copyLayer_correct {n : Nat} (C : F2Circ n) (x : Fin n → Bool) (hacyc : F2Acyclic C) :
    ∀ t g, g < C.gates.length → f2Depth C g ≤ t →
      copyLayerEval C x t g = f2Eval C x g := by
  intro t
  induction t with
  | zero =>
    intro g hg hd
    cases hget : C.gates[g]? with
    | none => simp [copyLayerEval, f2Eval, f2EvalAux, hget]
    | some gate =>
      cases gate with
      | const0 => simp [copyLayerEval, f2Eval, f2EvalAux, hget]
      | const1 => simp [copyLayerEval, f2Eval, f2EvalAux, hget]
      | posIn i => simp [copyLayerEval, f2Eval, f2EvalAux, hget]
      | notG u => simp [f2Depth, f2DepthAux, hget] at hd
      | andG u v => simp [f2Depth, f2DepthAux, hget] at hd
      | orG u v => simp [f2Depth, f2DepthAux, hget] at hd
  | succ t ih =>
    intro g hg hd
    have ha := hacyc g hg
    cases hget : C.gates[g]? with
    | none => simp [copyLayerEval, f2Eval, f2EvalAux, hget]
    | some gate =>
      rw [hget] at ha
      cases gate with
      | const0 =>
        simp only [copyLayerEval, hget]
        exact ih g hg (by simp [f2Depth, f2DepthAux, hget])
      | const1 =>
        simp only [copyLayerEval, hget]
        exact ih g hg (by simp [f2Depth, f2DepthAux, hget])
      | posIn i =>
        simp only [copyLayerEval, hget]
        exact ih g hg (by simp [f2Depth, f2DepthAux, hget])
      | notG u =>
        dsimp only at ha
        have hdu : f2Depth C u ≤ t := by
          have hirr := f2DepthAux_irrel C hacyc g (u + 1) u (by omega) ha (by omega)
          simp only [f2Depth, f2DepthAux, hget] at hd
          unfold f2Depth; rw [← hirr]; omega
        have heu := f2EvalAux_irrel C x hacyc g (u + 1) u (by omega) ha (by omega)
        simp only [copyLayerEval, hget, f2Eval, f2EvalAux]
        rw [ih u (by omega) hdu, heu]; rfl
      | andG u v =>
        dsimp only at ha
        have hdu : f2Depth C u ≤ t := by
          have hirr := f2DepthAux_irrel C hacyc g (u + 1) u (by omega) ha.1 (by omega)
          simp only [f2Depth, f2DepthAux, hget] at hd
          unfold f2Depth; rw [← hirr]; omega
        have hdv : f2Depth C v ≤ t := by
          have hirr := f2DepthAux_irrel C hacyc g (v + 1) v (by omega) ha.2 (by omega)
          simp only [f2Depth, f2DepthAux, hget] at hd
          unfold f2Depth; rw [← hirr]; omega
        have heu := f2EvalAux_irrel C x hacyc g (u + 1) u (by omega) ha.1 (by omega)
        have hev := f2EvalAux_irrel C x hacyc g (v + 1) v (by omega) ha.2 (by omega)
        simp only [copyLayerEval, hget, f2Eval, f2EvalAux]
        rw [ih u (by omega) hdu, ih v (by omega) hdv, heu, hev]; rfl
      | orG u v =>
        dsimp only at ha
        have hdu : f2Depth C u ≤ t := by
          have hirr := f2DepthAux_irrel C hacyc g (u + 1) u (by omega) ha.1 (by omega)
          simp only [f2Depth, f2DepthAux, hget] at hd
          unfold f2Depth; rw [← hirr]; omega
        have hdv : f2Depth C v ≤ t := by
          have hirr := f2DepthAux_irrel C hacyc g (v + 1) v (by omega) ha.2 (by omega)
          simp only [f2Depth, f2DepthAux, hget] at hd
          unfold f2Depth; rw [← hirr]; omega
        have heu := f2EvalAux_irrel C x hacyc g (u + 1) u (by omega) ha.1 (by omega)
        have hev := f2EvalAux_irrel C x hacyc g (v + 1) v (by omega) ha.2 (by omega)
        simp only [copyLayerEval, hget, f2Eval, f2EvalAux]
        rw [ih u (by omega) hdu, ih v (by omega) hdv, heu, hev]; rfl

/-! ### End-to-end bridge: magma generation tree → 3-node cherry lift → padded R_pair & INDEX family -/

inductive GenTree (α : Type) where
  | leaf (a : α) : GenTree α
  | node (l r : GenTree α) : GenTree α

def GenTree.hs {α : Type} : GenTree α → Nat
  | .leaf _ => 0
  | .node l r => hsStep l.hs r.hs

def genShape {α : Type} : GenTree α → Shape
  | .leaf _ => .leaf
  | .node l r => .node (genShape l) (genShape r)

theorem genShape_hs {α : Type} (gt : GenTree α) : (genShape gt).hs = gt.hs := by
  induction gt with
  | leaf _ => rfl
  | node l r ihl ihr => simp [genShape, Shape.hs, GenTree.hs, ihl, ihr]

def ValidGen {α : Type} (B : α → Bool) : GenTree α → Prop
  | .leaf a => B a = true
  | .node l r => ValidGen B l ∧ ValidGen B r

def evalGen {α : Type} (op : α → α → α) : GenTree α → α
  | .leaf a => a
  | .node l r => op (evalGen op l) (evalGen op r)

/-- 3-node cherry lift matching `05h` Lemma B and `SacMagma.lean` (so both sides can produce `V`). -/
def liftShape : Shape → Shape
  | .leaf => .node .leaf .leaf
  | .node l r => .node (liftShape l) (liftShape r)

theorem liftShape_hs (s : Shape) : (liftShape s).hs = s.hs + 1 := by
  induction s with
  | leaf => decide
  | node l r ihl ihr =>
    by_cases h : l.hs = r.hs <;> simp [liftShape, Shape.hs, ihl, ihr, hsStep, h] <;> omega

def allVTree {S : Type} : Shape → Tree (GSym S)
  | .leaf => .leaf .V
  | .node l r => .node .V (allVTree l) (allVTree r)

theorem allVTree_shape {S : Type} (sh : Shape) : (allVTree (S := S) sh).shape = sh := by
  induction sh with
  | leaf => rfl
  | node l r ihl ihr => simp [allVTree, Tree.shape, ihl, ihr]

theorem allVTree_liftShape_evalU {S : Type} [DecidableEq S]
    (B : S → Bool) (op : S → S → S) (t : S) (sh : Shape) :
    evalU B op t (allVTree (liftShape sh)) = .V := by
  induction sh with
  | leaf => rfl
  | node l r ihl ihr =>
    change stepU B op t (evalU B op t (allVTree (liftShape l)))
      (evalU B op t (allVTree (liftShape r))) .V = .V
    rw [ihl, ihr]; rfl

def liftGenTree {S : Type} : GenTree S → Tree (GSym S)
  | .leaf b => .node (.elem b) (.leaf .V) (.leaf .V)
  | .node l r => .node .V (liftGenTree l) (liftGenTree r)

theorem liftGenTree_shape {S : Type} (gt : GenTree S) :
    (liftGenTree gt).shape = liftShape (genShape gt) := by
  induction gt with
  | leaf _ => rfl
  | node l r ihl ihr => simp [liftGenTree, Tree.shape, liftShape, genShape, ihl, ihr]

theorem liftGenTree_hs {S : Type} (gt : GenTree S) :
    (liftGenTree gt).shape.hs = gt.hs + 1 := by
  rw [liftGenTree_shape, liftShape_hs, genShape_hs]

theorem liftGenTree_evalU {S : Type} [DecidableEq S]
    (B : S → Bool) (op : S → S → S) (t : S)
    {gt : GenTree S} (hv : ValidGen B gt) :
    evalU B op t (liftGenTree gt) = .elem (evalGen op gt) := by
  induction gt with
  | leaf b =>
    simp only [liftGenTree, evalU, stepU, ValidGen] at hv ⊢
    simp [hv, evalGen]
  | node l r ihl ihr =>
    change stepU B op t (evalU B op t (liftGenTree l)) (evalU B op t (liftGenTree r)) .V =
      .elem (op (evalGen op l) (evalGen op r))
    rw [ihl hv.1, ihr hv.2]; rfl

theorem magma_to_pad_rpair {S : Type} [DecidableEq S] {P : Nat}
    (B : S → Bool) (op : S → S → S) (t : S)
    {gt : GenTree S} {Bslices : Nat}
    (hv : ValidGen B gt) (heval : evalGen op gt = t) (hhs : gt.hs ≤ Bslices + 1) :
    let sideT := embedTree (P := P) (liftGenTree gt)
    let sideV := embedTree (P := P) (allVTree (liftShape (genShape gt)))
    sideT.shape = sideV.shape ∧
    sideT.shape.hs = gt.hs + 1 ∧
    sideT.shape.hs ≤ Bslices + 2 ∧
    padEvalU B op t sideT = .orig (.elem t) ∧
    padEvalU B op t sideV = .orig .V ∧
    RPairLePad (P := P) B op t (Bslices + 2) (.orig (.elem t)) (.orig .V) := by
  intro sideT sideV
  have hsh : sideT.shape = sideV.shape := by
    simp only [sideT, sideV, embedTree, mapTree_shape, liftGenTree_shape, allVTree_shape]
  have hhs_eq : sideT.shape.hs = gt.hs + 1 := by
    simp only [sideT, embedTree, mapTree_shape, liftGenTree_hs]
  have hhs_le : sideT.shape.hs ≤ Bslices + 2 := by omega
  have heT : padEvalU B op t sideT = .orig (.elem t) := by
    simp only [sideT, pad_evalU_embed, liftGenTree_evalU B op t hv, heval]
  have heV : padEvalU B op t sideV = .orig .V := by
    simp only [sideV, pad_evalU_embed, allVTree_liftShape_evalU]
  exact ⟨hsh, hhs_eq, hhs_le, heT, heV, ⟨sideT, sideV, hsh, hhs_le, heT, heV⟩⟩

def repeatLeftShape (side : Shape) : Nat → Shape → Shape
  | 0, acc => acc
  | m + 1, acc => .node (repeatLeftShape side m acc) side

theorem repeatLeftShape_hs_le (side : Shape) (m : Nat) (acc : Shape) :
    (repeatLeftShape side m acc).hs ≤ max acc.hs (side.hs + 1) := by
  induction m with
  | zero => exact Nat.le_max_left _ _
  | succ m ih =>
    simp only [repeatLeftShape, Shape.hs]
    have hstep := hsStep_le_max_succ (repeatLeftShape side m acc).hs side.hs
    omega

def getBit : List Bool → Nat → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: bs, j + 1 => getBit bs j

theorem getBit_ext {l₁ l₂ : List Bool} (hlen : l₁.length = l₂.length)
    (h : ∀ j < l₁.length, getBit l₁ j = getBit l₂ j) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a t₁ ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons b t₂ =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hhead : a = b := h 0 (by simp)
      have htail : t₁ = t₂ := ih hlen (fun j hj => h (j + 1) (by simp; omega))
      rw [hhead, htail]

/-- Concrete padded INDEX family keeping the 5-node `W` witness as spine base (HS = 1). -/
def padEncodeTree {S : Type} {P : Nat}
    (sideT sideV : Tree (PadSym S P)) : List Bool → Tree (PadSym S P)
  | [] => padWitnessTree (.orig .W)
  | b :: bs => .node (.orig .V) (padEncodeTree sideT sideV bs) (if b then sideV else sideT)

theorem padEncodeTree_shape {S : Type} {P : Nat}
    {sideT sideV : Tree (PadSym S P)} (hsh : sideT.shape = sideV.shape) (bits : List Bool) :
    (padEncodeTree sideT sideV bits).shape =
      repeatLeftShape sideT.shape bits.length (padWitnessTree (S := S) (P := P) (.orig .W)).shape := by
  induction bits with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp [padEncodeTree, Tree.shape, repeatLeftShape, ih, hsh]

theorem padEncodeTree_hs_le {S : Type} {P : Nat}
    {sideT sideV : Tree (PadSym S P)} (hsh : sideT.shape = sideV.shape) (bits : List Bool) :
    (padEncodeTree sideT sideV bits).shape.hs ≤ max 1 (sideT.shape.hs + 1) := by
  rw [padEncodeTree_shape hsh bits]
  have hrep := repeatLeftShape_hs_le sideT.shape bits.length
    (padWitnessTree (S := S) (P := P) (.orig .W)).shape
  have hw : (padWitnessTree (S := S) (P := P) (.orig .W)).shape.hs = 1 := rfl
  omega

theorem padEncodeTree_evalU {S : Type} [DecidableEq S] {P : Nat}
    (B : S → Bool) (op : S → S → S) (t : S)
    {sideT sideV : Tree (PadSym S P)}
    (heT : padEvalU B op t sideT = .orig (.elem t))
    (heV : padEvalU B op t sideV = .orig .V)
    (bits : List Bool) :
    padEvalU B op t (padEncodeTree sideT sideV bits) = .orig .W := by
  induction bits with
  | nil => exact padWitnessTree_evalU B op t (.orig .W)
  | cons b bs ih =>
    cases b with
    | false =>
      change padStepU B op t (padEvalU B op t (padEncodeTree sideT sideV bs))
        (padEvalU B op t sideT) (.orig .V) = .orig .W
      rw [ih, heT]; simp [padStepU, projState, projSym, stepU]
    | true =>
      change padStepU B op t (padEvalU B op t (padEncodeTree sideT sideV bs))
        (padEvalU B op t sideV) (.orig .V) = .orig .W
      rw [ih, heV]; simp [padStepU, projState, projSym, stepU]

private theorem padEncodeTree_evalM_AD {S : Type} [DecidableEq S] {P : Nat}
    (B : S → Bool) (op : S → S → S) (t : S)
    {sideT sideV : Tree (PadSym S P)}
    (heT : padEvalU B op t sideT = .orig (.elem t))
    (heV : padEvalU B op t sideV = .orig .V)
    (bits : List Bool) {j : Nat} (hj : j < bits.length) :
    padEvalM B op t (padEncodeTree sideT sideV bits) (spinePath j) =
      if getBit bits j then .orig .A else .orig .D := by
  induction bits generalizing j with
  | nil => simp at hj
  | cons b bs ih =>
    cases j with
    | zero =>
      have hw := padEncodeTree_evalU B op t heT heV bs
      cases b with
      | false =>
        change padStepM (padEvalU B op t (padEncodeTree sideT sideV bs)) (padEvalU B op t sideT) = .orig .D
        rw [hw, heT]; rfl
      | true =>
        change padStepM (padEvalU B op t (padEncodeTree sideT sideV bs)) (padEvalU B op t sideV) = .orig .A
        rw [hw, heV]; rfl
    | succ j' =>
      have hj' : j' < bs.length := by simp at hj; omega
      have hrec := ih hj'
      cases b with
      | false =>
        change padStepU B op t (padEvalM B op t (padEncodeTree sideT sideV bs) (spinePath j'))
          (padEvalU B op t sideT) (.orig .V) = if getBit bs j' then .orig .A else .orig .D
        rw [hrec, heT]; cases getBit bs j' <;> simp [padStepU, projState, projSym, stepU]
      | true =>
        change padStepU B op t (padEvalM B op t (padEncodeTree sideT sideV bs) (spinePath j'))
          (padEvalU B op t sideV) (.orig .V) = if getBit bs j' then .orig .A else .orig .D
        rw [hrec, heV]; cases getBit bs j' <;> simp [padStepU, projState, projSym, stepU]

theorem padEncodeTree_readout {S : Type} [DecidableEq S] {P : Nat}
    (B : S → Bool) (op : S → S → S) (t : S)
    {sideT sideV : Tree (PadSym S P)}
    (heT : padEvalU B op t sideT = .orig (.elem t))
    (heV : padEvalU B op t sideV = .orig .V)
    (bits : List Bool) {j : Nat} (hj : j < bits.length) :
    padOut (padEvalM B op t (padEncodeTree sideT sideV bits) (spinePath j)) = getBit bits j := by
  rw [padEncodeTree_evalM_AD B op t heT heV bits hj]
  cases getBit bits j <;> rfl

theorem padEncodeTree_ansTable_injective {S : Type} [DecidableEq S] {P : Nat}
    (B : S → Bool) (op : S → S → S) (t : S)
    {sideT sideV : Tree (PadSym S P)}
    (heT : padEvalU B op t sideT = .orig (.elem t))
    (heV : padEvalU B op t sideV = .orig .V)
    {bits₁ bits₂ : List Bool} (hlen : bits₁.length = bits₂.length)
    (htab : padAnsTable B op t (padEncodeTree sideT sideV bits₁) =
            padAnsTable B op t (padEncodeTree sideT sideV bits₂)) :
    bits₁ = bits₂ := by
  apply getBit_ext hlen
  intro j hj
  have h1 := padEncodeTree_readout B op t heT heV bits₁ hj
  have h2 := padEncodeTree_readout B op t heT heV bits₂ (hlen ▸ hj)
  have heq := congrFun htab (some (spinePath j))
  change padOut (padEvalM B op t (padEncodeTree sideT sideV bits₁) (spinePath j)) =
         padOut (padEvalM B op t (padEncodeTree sideT sideV bits₂) (spinePath j)) at heq
  rw [h1, h2] at heq
  exact heq

/-- Complete end-to-end Lean bridge: from any valid magma derivation tree of HS ≤ B + 1,
    single 3-node cherry lift + padding embedding gives R_pair^(≤ B+2)(t, V) directly,
    and attaching the SAME pair to the 5-node W base gives an HS ≤ B + 3 injective INDEX family. -/
theorem magma_to_pad_index_family {S : Type} [DecidableEq S] {P : Nat}
    (B : S → Bool) (op : S → S → S) (t : S)
    {gt : GenTree S} {Bslices : Nat}
    (hv : ValidGen B gt) (heval : evalGen op gt = t) (hhs : gt.hs ≤ Bslices + 1) :
    let sideT := embedTree (P := P) (liftGenTree gt)
    let sideV := embedTree (P := P) (allVTree (liftShape (genShape gt)))
    RPairLePad (P := P) B op t (Bslices + 2) (.orig (.elem t)) (.orig .V) ∧
    (∀ bits₁ bits₂ : List Bool, bits₁.length = bits₂.length →
      (padEncodeTree sideT sideV bits₁).shape = (padEncodeTree sideT sideV bits₂).shape) ∧
    (∀ bits : List Bool, (padEncodeTree sideT sideV bits).shape.hs ≤ Bslices + 3) ∧
    (∀ bits : List Bool, padEvalU B op t (padEncodeTree sideT sideV bits) = .orig .W) ∧
    (∀ bits : List Bool, ∀ j < bits.length,
      padOut (padEvalM B op t (padEncodeTree sideT sideV bits) (spinePath j)) = getBit bits j) ∧
    (∀ bits₁ bits₂ : List Bool, bits₁.length = bits₂.length →
      padAnsTable B op t (padEncodeTree sideT sideV bits₁) =
      padAnsTable B op t (padEncodeTree sideT sideV bits₂) → bits₁ = bits₂) := by
  intro sideT sideV
  obtain ⟨hsh, _, hhs_le, heT, heV, hrp⟩ := magma_to_pad_rpair (P := P) B op t hv heval hhs
  refine ⟨hrp, ?_, ?_, ?_, ?_, ?_⟩
  · intro b1 b2 hlen
    rw [padEncodeTree_shape hsh b1, padEncodeTree_shape hsh b2, hlen]
  · intro b
    have hbd : (padEncodeTree sideT sideV b).shape.hs ≤ max 1 (sideT.shape.hs + 1) :=
      padEncodeTree_hs_le hsh b
    have hle : sideT.shape.hs ≤ Bslices + 2 := hhs_le
    omega
  · exact padEncodeTree_evalU B op t heT heV
  · intro b j hj
    exact padEncodeTree_readout B op t heT heV b hj
  · intro b1 b2 hlen htab
    exact padEncodeTree_ansTable_injective B op t heT heV hlen htab

/-! ## Axiom audit -/

#print axioms Phase4Repair.pad_all_states_reachable_le_5
#print axioms Phase4Repair.pad_evalU_proj
#print axioms Phase4Repair.pad_evalM_proj
#print axioms Phase4Repair.pad_ansTable_proj
#print axioms Phase4Repair.pad_ansTable_embed
#print axioms Phase4Repair.pad_ansTable_set_eq
#print axioms Phase4Repair.pad_rpairLe_orig_iff
#print axioms Phase4Repair.alphaPad_ansTable_set_eq
#print axioms Phase4Repair.alphaPad_reach_le_preserved
#print axioms Phase4Repair.leftComb_hs
#print axioms Phase4Repair.leftComb_size
#print axioms Phase4Repair.f1_evalU_ne_Y
#print axioms Phase4Repair.f1_evalM_unique_Y
#print axioms Phase4Repair.f1_ansTable_in_list
#print axioms Phase4Repair.f1_leftComb_exact_lower
#print axioms Phase4Repair.ge1_ansTable_in_list
#print axioms Phase4Repair.ge1_leftComb_exact_lower
#print axioms Phase4Repair.copyLayer_correct
#print axioms Phase4Repair.allVTree_liftShape_evalU
#print axioms Phase4Repair.liftGenTree_evalU
#print axioms Phase4Repair.magma_to_pad_rpair
#print axioms Phase4Repair.padEncodeTree_hs_le
#print axioms Phase4Repair.padEncodeTree_readout
#print axioms Phase4Repair.padEncodeTree_ansTable_injective
#print axioms Phase4Repair.magma_to_pad_index_family

end Phase4Repair
