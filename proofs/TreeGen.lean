import Std
/- No mathlib. Standalone formalization for R9 Phase 2:
   Candidate GEN automaton A(S, op, B, t) and its verification variant A':
   - Lemma A: all states reachable by unmarked trees of at most 5 nodes.
   - Lemma B: (u, V) in R_pair(A) iff u in <B> (in particular (t, V)).
   - Lemma D: when t not in <B>, every tree's single-mark answer table falls in
     one of 3 shape-determined tables, so at most 3 distinct tables per skeleton.
   - Verification automaton A': R_FULL is unconditionally a fixed point of
     Phi_{A'}, and R_pair(A') = R_FULL iff t in <B>. -/
namespace TreeGen
set_option maxHeartbeats 2000000

inductive Shape where
  | leaf : Shape
  | node : Shape → Shape → Shape
  deriving DecidableEq

def Shape.size : Shape → Nat
  | .leaf => 1
  | .node l r => 1 + l.size + r.size

inductive Tree (α : Type) where
  | leaf (x : α) : Tree α
  | node (x : α) (l r : Tree α) : Tree α

def Tree.shape {α : Type} : Tree α → Shape
  | .leaf _ => .leaf
  | .node _ l r => .node l.shape r.shape

def SameShape {α β : Type} (t₁ : Tree α) (t₂ : Tree β) : Prop :=
  t₁.shape = t₂.shape

inductive Path where
  | here : Path
  | left : Path → Path
  | right : Path → Path
  deriving DecidableEq

def ValidPos : Shape → Path → Prop
  | _, .here => True
  | .leaf, .left _ => False
  | .leaf, .right _ => False
  | .node l _, .left p => ValidPos l p
  | .node _ r, .right p => ValidPos r p

inductive InGen {S : Type} (B : S → Bool) (op : S → S → S) : S → Prop where
  | base {b : S} : B b = true → InGen B op b
  | mul {u v : S} : InGen B op u → InGen B op v → InGen B op (op u v)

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

inductive IsVShape : Shape → Prop where
  | cherry : IsVShape (.node .leaf .leaf)
  | merge {l r : Shape} : IsVShape l → IsVShape r → IsVShape (.node l r)

def isVShapeBool : Shape → Bool
  | .leaf => false
  | .node .leaf .leaf => true
  | .node l r => isVShapeBool l && isVShapeBool r

theorem isVShapeBool_iff (s : Shape) : isVShapeBool s = true ↔ IsVShape s := by
  induction s with
  | leaf =>
    constructor
    · intro h; simp [isVShapeBool] at h
    · intro h; cases h
  | node l r ihl ihr =>
    cases l with
    | leaf =>
      cases r with
      | leaf =>
        simp [isVShapeBool]
        exact IsVShape.cherry
      | node rl rr =>
        constructor
        · intro h
          simp [isVShapeBool] at h
        · intro h
          cases h with
          | merge hl _ => cases hl
    | node ll lr =>
      constructor
      · intro h
        simp only [isVShapeBool, Bool.and_eq_true] at h
        exact IsVShape.merge (ihl.mp h.1) (ihr.mp h.2)
      · intro h
        cases h with
        | merge hl hr =>
          simp only [isVShapeBool, Bool.and_eq_true]
          exact ⟨ihl.mpr hl, ihr.mpr hr⟩

def allVTree {S : Type} : Shape → Tree (GSym S)
  | .leaf => .leaf .V
  | .node l r => .node .V (allVTree l) (allVTree r)

theorem allVTree_shape {S : Type} (s : Shape) : (allVTree (S := S) s).shape = s := by
  induction s with
  | leaf => rfl
  | node l r ihl ihr => simp [allVTree, Tree.shape, ihl, ihr]

def outState {S : Type} : GState S → Bool
  | .A => true
  | _ => false

section Candidate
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

/-! ## Lemma A: Constant-size (≤ 5 nodes) reachability of all states -/

def witnessTree : GState S → Tree (GSym S)
  | .L => .leaf .V
  | .V => .node .V (.leaf .V) (.leaf .V)
  | .elem s => .node (.elem s) (.leaf .V) (.node .V (.leaf .V) (.leaf .V))
  | .W => .node .W (.leaf .V) (.node .V (.leaf .V) (.leaf .V))
  | .A => .node .A (.leaf .V) (.node .V (.leaf .V) (.leaf .V))
  | .D => .node .D (.leaf .V) (.node .V (.leaf .V) (.leaf .V))

omit [DecidableEq S] in
theorem witnessTree_size_le_5 (q : GState S) : (witnessTree q).shape.size ≤ 5 := by
  cases q <;> simp [witnessTree, Tree.shape, Shape.size]

theorem witnessTree_evalU (B : S → Bool) (op : S → S → S) (t : S) (q : GState S) :
    evalU B op t (witnessTree q) = q := by
  cases q <;> rfl

theorem all_states_reachable_le_5 (B : S → Bool) (op : S → S → S) (t : S) (q : GState S) :
    ∃ T : Tree (GSym S), T.shape.size ≤ 5 ∧ evalU B op t T = q :=
  ⟨witnessTree q, witnessTree_size_le_5 q, witnessTree_evalU B op t q⟩

/-! ## Lemma B: Same-shape compatibility (u, V) ∈ R_pair(A) ↔ u ∈ ⟨B⟩ -/

private theorem stepU_ne_L (B : S → Bool) (op : S → S → S) (t : S)
    (ql qr : GState S) (x : GSym S) : stepU B op t ql qr x ≠ .L := by
  cases ql <;> cases qr <;> cases x <;> simp [stepU] <;> (try split) <;> simp

theorem evalU_eq_L_iff (B : S → Bool) (op : S → S → S) (t : S) (T : Tree (GSym S)) :
    evalU B op t T = .L ↔ ∃ x, T = .leaf x := by
  constructor
  · intro h
    cases T with
    | leaf x => exact ⟨x, rfl⟩
    | node x l r =>
      exact False.elim (stepU_ne_L B op t _ _ x h)
  · rintro ⟨x, rfl⟩
    rfl

private theorem stepU_eq_V_cases (B : S → Bool) (op : S → S → S) (t : S)
    (ql qr : GState S) (x : GSym S) (h : stepU B op t ql qr x = .V) :
    (ql = .L ∧ qr = .L) ∨ (ql = .V ∧ qr = .V) := by
  cases ql <;> cases qr <;> cases x <;> simp [stepU] at h <;> (try split at h) <;> simp_all

theorem evalU_eq_V_imp_vshape (B : S → Bool) (op : S → S → S) (t : S) (T : Tree (GSym S))
    (h : evalU B op t T = .V) : IsVShape T.shape := by
  induction T with
  | leaf _ => simp [evalU] at h
  | node x l r ihl ihr =>
    simp only [evalU] at h
    rcases stepU_eq_V_cases B op t _ _ x h with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · obtain ⟨xl, rfl⟩ := (evalU_eq_L_iff B op t l).mp hl
      obtain ⟨xr, rfl⟩ := (evalU_eq_L_iff B op t r).mp hr
      exact IsVShape.cherry
    · exact IsVShape.merge (ihl hl) (ihr hr)

theorem vshape_allVTree_evalU (B : S → Bool) (op : S → S → S) (t : S)
    {s : Shape} (hs : IsVShape s) : evalU B op t (allVTree s) = .V := by
  induction hs with
  | cherry => rfl
  | merge _ _ ihl ihr =>
    simp [allVTree, evalU, ihl, ihr, stepU]

private theorem shape_leaf_eq {α : Type} {T : Tree α} (h : T.shape = .leaf) :
    ∃ x, T = .leaf x := by
  cases T with
  | leaf x => exact ⟨x, rfl⟩
  | node _ _ _ => simp [Tree.shape] at h

private theorem vshape_evalU_closed_aux (B : S → Bool) (op : S → S → S) (t : S)
    {sh : Shape} (hs : IsVShape sh) :
    ∀ T : Tree (GSym S), T.shape = sh →
    evalU B op t T = .V ∨ evalU B op t T = .D ∨
      ∃ u, evalU B op t T = .elem u ∧ InGen B op u := by
  induction hs with
  | cherry =>
    intro T hT
    cases T with
    | leaf _ => simp [Tree.shape] at hT
    | node x l r =>
      simp only [Tree.shape, Shape.node.injEq] at hT
      obtain ⟨_, rfl⟩ := shape_leaf_eq hT.1
      obtain ⟨_, rfl⟩ := shape_leaf_eq hT.2
      cases x with
      | elem s =>
        by_cases hb : B s = true
        · right; right; exact ⟨s, by simp [evalU, stepU, hb], InGen.base hb⟩
        · left; simp [evalU, stepU, hb]
      | V => left; rfl
      | W => left; rfl
      | A => left; rfl
      | D => left; rfl
  | merge _ _ ihl ihr =>
    intro T hT
    cases T with
    | leaf _ => simp [Tree.shape] at hT
    | node x l r =>
      simp only [Tree.shape, Shape.node.injEq] at hT
      simp only [evalU]
      rcases ihl l hT.1 with hl | hl | ⟨u, hl, hu⟩ <;>
        rcases ihr r hT.2 with hr | hr | ⟨v, hr, hv⟩
      · left; simp [hl, hr, stepU]
      · right; left; simp [hl, hr, stepU]
      · right; left; simp [hl, hr, stepU]
      · right; left; simp [hl, hr, stepU]
      · right; left; simp [hl, hr, stepU]
      · right; left; simp [hl, hr, stepU]
      · right; left; simp [hl, hr, stepU]
      · right; left; simp [hl, hr, stepU]
      · right; right; exact ⟨op u v, by simp [hl, hr, stepU], InGen.mul hu hv⟩

theorem vshape_evalU_closed (B : S → Bool) (op : S → S → S) (t : S)
    (T : Tree (GSym S)) (hs : IsVShape T.shape) :
    evalU B op t T = .V ∨ evalU B op t T = .D ∨
      ∃ u, evalU B op t T = .elem u ∧ InGen B op u :=
  vshape_evalU_closed_aux B op t hs T rfl

theorem inGen_exists_vshape (B : S → Bool) (op : S → S → S) (t : S)
    {u : S} (hu : InGen B op u) :
    ∃ T : Tree (GSym S), IsVShape T.shape ∧ evalU B op t T = .elem u := by
  induction hu with
  | @base b hb =>
    refine ⟨.node (.elem b) (.leaf .V) (.leaf .V), IsVShape.cherry, ?_⟩
    simp [evalU, stepU, hb]
  | mul _ _ ihl ihr =>
    obtain ⟨Tl, hsl, hl⟩ := ihl
    obtain ⟨Tr, hsr, hr⟩ := ihr
    exact ⟨.node .V Tl Tr, IsVShape.merge hsl hsr, by simp [evalU, hl, hr, stepU]⟩

def RPair (B : S → Bool) (op : S → S → S) (t : S) (p q : GState S) : Prop :=
  ∃ T₁ T₂ : Tree (GSym S), SameShape T₁ T₂ ∧
    evalU B op t T₁ = p ∧ evalU B op t T₂ = q

theorem rpair_elem_V_iff (B : S → Bool) (op : S → S → S) (t : S) (u : S) :
    RPair B op t (.elem u) .V ↔ InGen B op u := by
  constructor
  · rintro ⟨T₁, T₂, hs, h₁, h₂⟩
    have hv₂ : IsVShape T₂.shape := evalU_eq_V_imp_vshape B op t T₂ h₂
    have hv₁ : IsVShape T₁.shape := hs.symm ▸ hv₂
    rcases vshape_evalU_closed B op t T₁ hv₁ with h | h | ⟨w, hw, hin⟩
    · rw [h₁] at h; cases h
    · rw [h₁] at h; cases h
    · rw [h₁] at hw; cases hw; exact hin
  · intro hu
    obtain ⟨T, hvs, hval⟩ := inGen_exists_vshape B op t hu
    refine ⟨T, allVTree T.shape, ?_, hval, vshape_allVTree_evalU B op t hvs⟩
    simp [SameShape, allVTree_shape]

theorem rpair_target_V_iff (B : S → Bool) (op : S → S → S) (t : S) :
    RPair B op t (.elem t) .V ↔ InGen B op t :=
  rpair_elem_V_iff B op t t

/-! ## Lemma D: NO-instance constant answer-table bound (≤ 3 tables) -/

private theorem stepU_A_or_D_left (B : S → Bool) (op : S → S → S) (t : S)
    (ql qr : GState S) (x : GSym S) (hq : ql = .A ∨ ql = .D) :
    stepU B op t ql qr x = .A ∨ stepU B op t ql qr x = .D := by
  rcases hq with rfl | rfl
  · cases qr with
    | elem r => dsimp only [stepU]; split <;> simp
    | L => right; rfl
    | V => left; rfl
    | W => right; rfl
    | A => right; rfl
    | D => right; rfl
  · cases qr <;> right <;> rfl

private theorem stepU_A_or_D_right (B : S → Bool) (op : S → S → S) (t : S)
    (ql qr : GState S) (x : GSym S) (hq : qr = .A ∨ qr = .D) :
    stepU B op t ql qr x = .D := by
  rcases hq with rfl | rfl <;> cases ql <;> simp [stepU]

theorem evalM_A_or_D (B : S → Bool) (op : S → S → S) (t : S)
    (T : Tree (GSym S)) (p : Path) :
    evalM B op t T p = .A ∨ evalM B op t T p = .D := by
  induction T generalizing p with
  | leaf _ => right; rfl
  | node x l r ihl ihr =>
    cases p with
    | here =>
      simp only [evalM]
      cases evalU B op t l <;> cases evalU B op t r <;> simp [stepM]
    | left p' =>
      simp only [evalM]
      exact stepU_A_or_D_left B op t _ _ x (ihl p')
    | right p' =>
      right
      simp only [evalM]
      exact stepU_A_or_D_right B op t _ _ x (ihr p')

theorem evalM_right_eq_D (B : S → Bool) (op : S → S → S) (t : S)
    (x : GSym S) (l r : Tree (GSym S)) (p : Path) :
    evalM B op t (.node x l r) (.right p) = .D := by
  simp only [evalM]
  exact stepU_A_or_D_right B op t _ _ x (evalM_A_or_D B op t r p)

private theorem stepU_left_A_imp_W (B : S → Bool) (op : S → S → S) (t : S)
    (ql qr : GState S) (x : GSym S) (h : stepU B op t ql qr x = .A) (hql : ql = .A) :
    stepU B op t .W qr x = .W := by
  subst hql
  cases qr <;> simp [stepU] at h ⊢ <;> (try split at h) <;> simp_all

theorem evalM_eq_A_imp_evalU_W (B : S → Bool) (op : S → S → S) (t : S)
    (T : Tree (GSym S)) (p : Path) (h : evalM B op t T p = .A) :
    evalU B op t T = .W := by
  induction T generalizing p with
  | leaf _ => simp [evalM] at h
  | node x l r ihl _ =>
    cases p with
    | here =>
      simp only [evalM] at h
      cases hl : evalU B op t l <;> cases hr : evalU B op t r <;>
        simp [hl, hr, stepM] at h
      simp [evalU, hl, hr, stepU]
    | left p' =>
      simp only [evalM] at h
      rcases evalM_A_or_D B op t l p' with hmA | hmD
      · have hW : evalU B op t l = .W := ihl p' hmA
        rw [hmA] at h
        simp only [evalU, hW]
        exact stepU_left_A_imp_W B op t .A _ x h rfl
      · rw [hmD] at h
        cases evalU B op t r <;> simp [stepU] at h
    | right p' =>
      rw [evalM_right_eq_D] at h
      cases h

theorem evalU_eq_A_imp_evalM_D (B : S → Bool) (op : S → S → S) (t : S)
    (T : Tree (GSym S)) (hA : evalU B op t T = .A) (p : Path) :
    evalM B op t T p = .D := by
  rcases evalM_A_or_D B op t T p with hmA | hmD
  · have hW := evalM_eq_A_imp_evalU_W B op t T p hmA
    rw [hA] at hW; cases hW
  · exact hmD

def isWMarkPos : Shape → Path → Bool
  | .leaf, _ => false
  | .node .leaf _, _ => false
  | .node _ r, .here => isVShapeBool r
  | .node l _, .left p => isWMarkPos l p
  | .node _ _, .right _ => false

private theorem stepU_eq_W_cases (B : S → Bool) (op : S → S → S) (t : S)
    (ql qr : GState S) (x : GSym S) (h : stepU B op t ql qr x = .W) :
    (ql = .L ∧ qr = .V ∧ x = .W) ∨
    (ql = .W ∧ qr = .elem t) ∨
    (ql = .W ∧ qr = .V) := by
  cases ql <;> cases qr <;> cases x <;> simp [stepU] at h <;> (try split at h) <;> simp_all

theorem evalU_eq_W_evalM_iff (B : S → Bool) (op : S → S → S) (t : S)
    (ht : ¬ InGen B op t) (T : Tree (GSym S)) (hW : evalU B op t T = .W) (p : Path) :
    evalM B op t T p = .A ↔ isWMarkPos T.shape p = true := by
  induction T generalizing p with
  | leaf _ => simp [evalU] at hW
  | node x l r ihl _ =>
    simp only [evalU] at hW
    rcases stepU_eq_W_cases B op t _ _ x hW with ⟨hl, hr, _⟩ | ⟨hl, hr⟩ | ⟨hl, hr⟩
    · -- ql = L, qr = V
      obtain ⟨xl, rfl⟩ := (evalU_eq_L_iff B op t l).mp hl
      cases p with
      | here => simp [evalM, hl, hr, stepM, Tree.shape, isWMarkPos]
      | left _ => simp [evalM, hr, stepU, Tree.shape, isWMarkPos]
      | right p' =>
        rw [evalM_right_eq_D]
        simp [Tree.shape, isWMarkPos]
    · -- ql = W, qr = elem t
      have hnv : isVShapeBool r.shape = false := by
        cases hv : isVShapeBool r.shape
        · rfl
        · exfalso
          have hvs : IsVShape r.shape := (isVShapeBool_iff r.shape).mp hv
          rcases vshape_evalU_closed B op t r hvs with h | h | ⟨u, hu, hin⟩
          · rw [hr] at h; cases h
          · rw [hr] at h; cases h
          · rw [hr] at hu; cases hu; exact ht hin
      cases p with
      | here =>
        cases l with
        | leaf _ => simp [evalU] at hl
        | node _ _ _ =>
          simp [evalM, hl, hr, stepM, Tree.shape, isWMarkPos, hnv]
      | left p' =>
        have hih := ihl hl p'
        cases l with
        | leaf _ => simp [evalU] at hl
        | node xl ll lr =>
          simp only [Tree.shape] at hih
          simp only [evalM, hr, Tree.shape, isWMarkPos]
          rw [← hih]
          rcases evalM_A_or_D B op t (.node xl ll lr) p' with hmA | hmD
          · simp [hmA, stepU]
          · simp [hmD, stepU]
      | right p' =>
        rw [evalM_right_eq_D]
        cases l with
        | leaf _ => simp [evalU] at hl
        | node _ _ _ => simp [Tree.shape, isWMarkPos]
    · -- ql = W, qr = V
      have hv : isVShapeBool r.shape = true :=
        (isVShapeBool_iff r.shape).mpr (evalU_eq_V_imp_vshape B op t r hr)
      cases p with
      | here =>
        cases l with
        | leaf _ => simp [evalU] at hl
        | node _ _ _ =>
          simp [evalM, hl, hr, stepM, Tree.shape, isWMarkPos, hv]
      | left p' =>
        have hih := ihl hl p'
        cases l with
        | leaf _ => simp [evalU] at hl
        | node xl ll lr =>
          simp only [Tree.shape] at hih
          simp only [evalM, hr, Tree.shape, isWMarkPos]
          rw [← hih]
          rcases evalM_A_or_D B op t (.node xl ll lr) p' with hmA | hmD
          · simp [hmA, stepU]
          · simp [hmD, stepU]
      | right p' =>
        rw [evalM_right_eq_D]
        cases l with
        | leaf _ => simp [evalU] at hl
        | node _ _ _ => simp [Tree.shape, isWMarkPos]

def ansTable (B : S → Bool) (op : S → S → S) (t : S)
    (T : Tree (GSym S)) : Option Path → Bool
  | none => outState (evalU B op t T)
  | some p => outState (evalM B op t T p)

def allFalse : Option Path → Bool
  | _ => false

def onlyUnmarked : Option Path → Bool
  | none => true
  | some _ => false

def wTable (s : Shape) : Option Path → Bool
  | none => false
  | some p => isWMarkPos s p

theorem ansTable_trichotomy (B : S → Bool) (op : S → S → S) (t : S)
    (ht : ¬ InGen B op t) (T : Tree (GSym S)) :
    ansTable B op t T = allFalse ∨
    ansTable B op t T = onlyUnmarked ∨
    ansTable B op t T = wTable T.shape := by
  cases hU : evalU B op t T with
  | A =>
    right; left
    funext q
    cases q with
    | none => simp [ansTable, hU, outState, onlyUnmarked]
    | some p =>
      have hd := evalU_eq_A_imp_evalM_D B op t T hU p
      simp [ansTable, hd, outState, onlyUnmarked]
  | W =>
    right; right
    funext q
    cases q with
    | none => simp [ansTable, hU, outState, wTable]
    | some p =>
      have hiff := evalU_eq_W_evalM_iff B op t ht T hU p
      simp only [ansTable, wTable]
      rcases evalM_A_or_D B op t T p with hmA | hmD
      · rw [hmA, hiff.mp hmA]; rfl
      · rw [hmD]
        cases hb : isWMarkPos T.shape p
        · rfl
        · have := hiff.mpr hb; rw [hmD] at this; cases this
  | elem _ =>
    left; funext q; cases q with
    | none => simp [ansTable, hU, outState, allFalse]
    | some p =>
      rcases evalM_A_or_D B op t T p with hmA | hmD
      · have hW := evalM_eq_A_imp_evalU_W B op t T p hmA; rw [hU] at hW; cases hW
      · simp [ansTable, hmD, outState, allFalse]
  | L =>
    left; funext q; cases q with
    | none => simp [ansTable, hU, outState, allFalse]
    | some p =>
      rcases evalM_A_or_D B op t T p with hmA | hmD
      · have hW := evalM_eq_A_imp_evalU_W B op t T p hmA; rw [hU] at hW; cases hW
      · simp [ansTable, hmD, outState, allFalse]
  | V =>
    left; funext q; cases q with
    | none => simp [ansTable, hU, outState, allFalse]
    | some p =>
      rcases evalM_A_or_D B op t T p with hmA | hmD
      · have hW := evalM_eq_A_imp_evalU_W B op t T p hmA; rw [hU] at hW; cases hW
      · simp [ansTable, hmD, outState, allFalse]
  | D =>
    left; funext q; cases q with
    | none => simp [ansTable, hU, outState, allFalse]
    | some p =>
      rcases evalM_A_or_D B op t T p with hmA | hmD
      · have hW := evalM_eq_A_imp_evalU_W B op t T p hmA; rw [hU] at hW; cases hW
      · simp [ansTable, hmD, outState, allFalse]

private theorem pairwise_ne_le_3 {α β : Type} (f : α → β) (a b c : β) (l : List α)
    (hnd : l.Pairwise (fun x y => f x ≠ f y))
    (hmem : ∀ x ∈ l, f x = a ∨ f x = b ∨ f x = c) : l.length ≤ 3 := by
  match l with
  | [] => simp
  | [_] => simp
  | [_, _] => simp
  | [_, _, _] => simp
  | x₁ :: x₂ :: x₃ :: x₄ :: rest =>
    exfalso
    have h₁ := hmem x₁ (by simp)
    have h₂ := hmem x₂ (by simp)
    have h₃ := hmem x₃ (by simp)
    have h₄ := hmem x₄ (by simp)
    rw [List.pairwise_cons] at hnd
    have h12 : f x₁ ≠ f x₂ := hnd.1 x₂ (by simp)
    have h13 : f x₁ ≠ f x₃ := hnd.1 x₃ (by simp)
    have h14 : f x₁ ≠ f x₄ := hnd.1 x₄ (by simp)
    have hnd2 := hnd.2
    rw [List.pairwise_cons] at hnd2
    have h23 : f x₂ ≠ f x₃ := hnd2.1 x₃ (by simp)
    have h24 : f x₂ ≠ f x₄ := hnd2.1 x₄ (by simp)
    have hnd3 := hnd2.2
    rw [List.pairwise_cons] at hnd3
    have h34 : f x₃ ≠ f x₄ := hnd3.1 x₄ (by simp)
    rcases h₁ with e₁ | e₁ | e₁ <;> rcases h₂ with e₂ | e₂ | e₂ <;>
      rcases h₃ with e₃ | e₃ | e₃ <;> rcases h₄ with e₄ | e₄ | e₄ <;>
      simp_all

theorem no_instance_distinct_tables_le_3 (B : S → Bool) (op : S → S → S) (t : S)
    (ht : ¬ InGen B op t) (s : Shape) (ts : List (Tree (GSym S)))
    (hsh : ∀ T ∈ ts, T.shape = s)
    (hnd : ts.Pairwise (fun a b => ansTable B op t a ≠ ansTable B op t b)) :
    ts.length ≤ 3 :=
  pairwise_ne_le_3 (ansTable B op t) allFalse onlyUnmarked (wTable s) ts hnd
    (fun T hT => by
      have h := ansTable_trichotomy B op t ht T
      rw [hsh T hT] at h
      exact h)

/-! ## Verification Automaton A': P-completeness of verifying R = R_pair(A') -/

def stepU' (B : S → Bool) (op : S → S → S) (t : S)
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
  | .V, .V =>
    match x with
    | .D => .D
    | _ => .V
  | .elem u, .V =>
    if u = t then
      match x with
      | .elem s => .elem s
      | .W => .W
      | .A => .A
      | .D => .D
      | .V => .D
    else .D
  | .elem u, .elem v => .elem (op u v)
  | .W, .elem r => if r = t then .W else .D
  | .W, .V => .W
  | .A, .elem r => if r = t then .A else .D
  | .A, .V => .A
  | _, _ => .D

def evalU' (B : S → Bool) (op : S → S → S) (t : S) : Tree (GSym S) → GState S
  | .leaf _ => .L
  | .node x l r => stepU' B op t (evalU' B op t l) (evalU' B op t r) x

def RPair' (B : S → Bool) (op : S → S → S) (t : S) (p q : GState S) : Prop :=
  ∃ T₁ T₂ : Tree (GSym S), SameShape T₁ T₂ ∧
    evalU' B op t T₁ = p ∧ evalU' B op t T₂ = q

def RFull (p q : GState S) : Prop :=
  (p = .L ∧ q = .L) ∨ (p ≠ .L ∧ q ≠ .L)

def Phi' (B : S → Bool) (op : S → S → S) (t : S)
    (R : GState S → GState S → Prop) (p q : GState S) : Prop :=
  (p = .L ∧ q = .L) ∨
  ∃ l₁ l₂ r₁ r₂ x₁ x₂, R l₁ l₂ ∧ R r₁ r₂ ∧
    stepU' B op t l₁ r₁ x₁ = p ∧ stepU' B op t l₂ r₂ x₂ = q

theorem verify_all_states_le_5 (B : S → Bool) (op : S → S → S) (t : S) (q : GState S) :
    ∃ T : Tree (GSym S), T.shape.size ≤ 5 ∧ evalU' B op t T = q :=
  ⟨witnessTree q, witnessTree_size_le_5 q, by cases q <;> rfl⟩

private theorem stepU'_ne_L (B : S → Bool) (op : S → S → S) (t : S)
    (ql qr : GState S) (x : GSym S) : stepU' B op t ql qr x ≠ .L := by
  cases ql <;> cases qr <;> cases x <;> simp [stepU'] <;> (try split) <;> simp

private theorem exists_sym_for_nonLV (B : S → Bool) (op : S → S → S) (t : S)
    (q : GState S) (hL : q ≠ .L) (hV : q ≠ .V) :
    ∃ x : GSym S, stepU' B op t .L .V x = q ∧ stepU' B op t (.elem t) .V x = q := by
  cases q with
  | elem s => exact ⟨.elem s, rfl, by simp [stepU']⟩
  | W => exact ⟨.W, rfl, by simp [stepU']⟩
  | A => exact ⟨.A, rfl, by simp [stepU']⟩
  | D => exact ⟨.D, rfl, by simp [stepU']⟩
  | L => exact False.elim (hL rfl)
  | V => exact False.elim (hV rfl)

theorem verify_RFull_fixed_point (B : S → Bool) (op : S → S → S) (t : S)
    (p q : GState S) : Phi' B op t RFull p q ↔ RFull p q := by
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨_, _, _, _, x₁, x₂, _, _, hp, hq⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · refine Or.inr ⟨?_, ?_⟩
      · intro h; rw [h] at hp; exact stepU'_ne_L B op t _ _ x₁ hp
      · intro h; rw [h] at hq; exact stepU'_ne_L B op t _ _ x₂ hq
  · rintro (⟨rfl, rfl⟩ | ⟨hpL, hqL⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · right
      by_cases hpV : p = .V
      · subst hpV
        by_cases hqV : q = .V
        · subst hqV
          exact ⟨.V, .V, .V, .V, .V, .V,
            Or.inr ⟨by simp, by simp⟩, Or.inr ⟨by simp, by simp⟩, rfl, rfl⟩
        · obtain ⟨x, _, hx⟩ := exists_sym_for_nonLV B op t q hqL hqV
          exact ⟨.V, .elem t, .V, .V, .V, x,
            Or.inr ⟨by simp, by simp⟩, Or.inr ⟨by simp, by simp⟩, rfl, hx⟩
      · by_cases hqV : q = .V
        · subst hqV
          obtain ⟨x, _, hx⟩ := exists_sym_for_nonLV B op t p hpL hpV
          exact ⟨.elem t, .V, .V, .V, x, .V,
            Or.inr ⟨by simp, by simp⟩, Or.inr ⟨by simp, by simp⟩, hx, rfl⟩
        · obtain ⟨x₁, hx₁, _⟩ := exists_sym_for_nonLV B op t p hpL hpV
          obtain ⟨x₂, hx₂, _⟩ := exists_sym_for_nonLV B op t q hqL hqV
          exact ⟨.L, .L, .V, .V, x₁, x₂,
            Or.inl ⟨rfl, rfl⟩, Or.inr ⟨by simp, by simp⟩, hx₁, hx₂⟩

private theorem evalU'_eq_L_iff (B : S → Bool) (op : S → S → S) (t : S) (T : Tree (GSym S)) :
    evalU' B op t T = .L ↔ ∃ x, T = .leaf x := by
  constructor
  · intro h
    cases T with
    | leaf x => exact ⟨x, rfl⟩
    | node x l r => exact False.elim (stepU'_ne_L B op t _ _ x h)
  · rintro ⟨x, rfl⟩; rfl

private theorem stepU'_eq_V_cases (B : S → Bool) (op : S → S → S) (t : S)
    (ql qr : GState S) (x : GSym S) (h : stepU' B op t ql qr x = .V) :
    (ql = .L ∧ qr = .L) ∨ (ql = .V ∧ qr = .V) := by
  cases ql <;> cases qr <;> cases x <;> simp [stepU'] at h <;> (try split at h) <;> simp_all

private theorem evalU'_eq_V_imp_vshape (B : S → Bool) (op : S → S → S) (t : S)
    (T : Tree (GSym S)) (h : evalU' B op t T = .V) : IsVShape T.shape := by
  induction T with
  | leaf _ => simp [evalU'] at h
  | node x l r ihl ihr =>
    simp only [evalU'] at h
    rcases stepU'_eq_V_cases B op t _ _ x h with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · obtain ⟨_, rfl⟩ := (evalU'_eq_L_iff B op t l).mp hl
      obtain ⟨_, rfl⟩ := (evalU'_eq_L_iff B op t r).mp hr
      exact IsVShape.cherry
    · exact IsVShape.merge (ihl hl) (ihr hr)

private theorem vshape_allVTree_evalU' (B : S → Bool) (op : S → S → S) (t : S)
    {s : Shape} (hs : IsVShape s) : evalU' B op t (allVTree s) = .V := by
  induction hs with
  | cherry => rfl
  | merge _ _ ihl ihr => simp [allVTree, evalU', ihl, ihr, stepU']

private theorem vshape_evalU'_closed_aux (B : S → Bool) (op : S → S → S) (t : S)
    (ht : ¬ InGen B op t) {sh : Shape} (hs : IsVShape sh) :
    ∀ T : Tree (GSym S), T.shape = sh →
    evalU' B op t T = .V ∨ evalU' B op t T = .D ∨
      ∃ u, evalU' B op t T = .elem u ∧ InGen B op u := by
  induction hs with
  | cherry =>
    intro T hT
    cases T with
    | leaf _ => simp [Tree.shape] at hT
    | node x l r =>
      simp only [Tree.shape, Shape.node.injEq] at hT
      obtain ⟨_, rfl⟩ := shape_leaf_eq hT.1
      obtain ⟨_, rfl⟩ := shape_leaf_eq hT.2
      cases x with
      | elem s =>
        by_cases hb : B s = true
        · right; right; exact ⟨s, by simp [evalU', stepU', hb], InGen.base hb⟩
        · left; simp [evalU', stepU', hb]
      | V => left; rfl
      | W => left; rfl
      | A => left; rfl
      | D => left; rfl
  | merge _ _ ihl ihr =>
    intro T hT
    cases T with
    | leaf _ => simp [Tree.shape] at hT
    | node x l r =>
      simp only [Tree.shape, Shape.node.injEq] at hT
      simp only [evalU']
      rcases ihl l hT.1 with hl | hl | ⟨u, hl, hu⟩ <;>
        rcases ihr r hT.2 with hr | hr | ⟨v, hr, hv⟩
      · cases x <;> simp [hl, hr, stepU']
      · right; left; simp [hl, hr, stepU']
      · right; left; simp [hl, hr, stepU']
      · right; left; simp [hl, hr, stepU']
      · right; left; simp [hl, hr, stepU']
      · right; left; simp [hl, hr, stepU']
      · have hne : u ≠ t := fun h => ht (h ▸ hu)
        right; left; simp [hl, hr, stepU', hne]
      · right; left; simp [hl, hr, stepU']
      · right; right; exact ⟨op u v, by simp [hl, hr, stepU'], InGen.mul hu hv⟩

private theorem vshape_evalU'_closed_when_not_inGen (B : S → Bool) (op : S → S → S) (t : S)
    (ht : ¬ InGen B op t) (T : Tree (GSym S)) (hs : IsVShape T.shape) :
    evalU' B op t T = .V ∨ evalU' B op t T = .D ∨
      ∃ u, evalU' B op t T = .elem u ∧ InGen B op u :=
  vshape_evalU'_closed_aux B op t ht hs T rfl

private theorem inGen_exists_vshape' (B : S → Bool) (op : S → S → S) (t : S)
    {u : S} (hu : InGen B op u) :
    ∃ T : Tree (GSym S), IsVShape T.shape ∧ evalU' B op t T = .elem u := by
  induction hu with
  | @base b hb =>
    refine ⟨.node (.elem b) (.leaf .V) (.leaf .V), IsVShape.cherry, ?_⟩
    simp [evalU', stepU', hb]
  | mul _ _ ihl ihr =>
    obtain ⟨Tl, hsl, hl⟩ := ihl
    obtain ⟨Tr, hsr, hr⟩ := ihr
    exact ⟨.node .V Tl Tr, IsVShape.merge hsl hsr, by simp [evalU', hl, hr, stepU']⟩

private theorem rpair'_step {B : S → Bool} {op : S → S → S} {t : S}
    {l₁ l₂ r₁ r₂ : GState S} (x₁ x₂ : GSym S)
    (hl : RPair' B op t l₁ l₂) (hr : RPair' B op t r₁ r₂) :
    RPair' B op t (stepU' B op t l₁ r₁ x₁) (stepU' B op t l₂ r₂ x₂) := by
  obtain ⟨Tl₁, Tl₂, hsl, hl₁, hl₂⟩ := hl
  obtain ⟨Tr₁, Tr₂, hsr, hr₁, hr₂⟩ := hr
  unfold SameShape at hsl hsr
  exact ⟨.node x₁ Tl₁ Tr₁, .node x₂ Tl₂ Tr₂,
    by simp [SameShape, Tree.shape, hsl, hsr],
    by simp [evalU', hl₁, hr₁], by simp [evalU', hl₂, hr₂]⟩

theorem verify_rpair_eq_RFull_iff (B : S → Bool) (op : S → S → S) (t : S) :
    (∀ p q, RPair' B op t p q ↔ RFull p q) ↔ InGen B op t := by
  constructor
  · intro hall
    exact Classical.byContradiction fun hnt => by
      have htv : RPair' B op t (.elem t) .V :=
        (hall (.elem t) .V).mpr (Or.inr ⟨by simp, by simp⟩)
      obtain ⟨T₁, T₂, hs, h₁, h₂⟩ := htv
      have hv₁ : IsVShape T₁.shape := hs.symm ▸ evalU'_eq_V_imp_vshape B op t T₂ h₂
      rcases vshape_evalU'_closed_when_not_inGen B op t hnt T₁ hv₁ with h | h | ⟨u, hu, hin⟩
      · rw [h₁] at h; cases h
      · rw [h₁] at h; cases h
      · rw [h₁] at hu; cases hu; exact hnt hin
  · intro ht
    obtain ⟨Tt, hvs, hval⟩ := inGen_exists_vshape' B op t ht
    have hLL : RPair' B op t .L .L := ⟨.leaf .V, .leaf .V, rfl, rfl, rfl⟩
    have hVV : RPair' B op t .V .V :=
      ⟨.node .V (.leaf .V) (.leaf .V), .node .V (.leaf .V) (.leaf .V), rfl, rfl, rfl⟩
    have hTV : RPair' B op t (.elem t) .V :=
      ⟨Tt, allVTree Tt.shape, by simp [SameShape, allVTree_shape],
        hval, vshape_allVTree_evalU' B op t hvs⟩
    have hVT : RPair' B op t .V (.elem t) :=
      ⟨allVTree Tt.shape, Tt, by simp [SameShape, allVTree_shape],
        vshape_allVTree_evalU' B op t hvs, hval⟩
    intro p q
    constructor
    · rintro ⟨T₁, T₂, hs, h₁, h₂⟩
      cases T₁ with
      | leaf _ =>
        cases T₂ with
        | leaf _ => exact Or.inl ⟨h₁.symm, h₂.symm⟩
        | node _ _ _ => simp [SameShape, Tree.shape] at hs
      | node x₁ l₁ r₁ =>
        cases T₂ with
        | leaf _ => simp [SameShape, Tree.shape] at hs
        | node x₂ l₂ r₂ =>
          exact Or.inr ⟨fun h => stepU'_ne_L B op t _ _ x₁ (h₁.trans h),
                        fun h => stepU'_ne_L B op t _ _ x₂ (h₂.trans h)⟩
    · rintro (⟨rfl, rfl⟩ | ⟨hpL, hqL⟩)
      · exact hLL
      · by_cases hpV : p = .V
        · subst hpV
          by_cases hqV : q = .V
          · subst hqV; exact hVV
          · obtain ⟨x, _, hx⟩ := exists_sym_for_nonLV B op t q hqL hqV
            have h := rpair'_step .V x hVT hVV
            rw [show stepU' B op t .V .V .V = .V from rfl, hx] at h
            exact h
        · by_cases hqV : q = .V
          · subst hqV
            obtain ⟨x, _, hx⟩ := exists_sym_for_nonLV B op t p hpL hpV
            have h := rpair'_step x .V hTV hVV
            rw [show stepU' B op t .V .V .V = .V from rfl, hx] at h
            exact h
          · obtain ⟨x₁, hx₁, _⟩ := exists_sym_for_nonLV B op t p hpL hpV
            obtain ⟨x₂, hx₂, _⟩ := exists_sym_for_nonLV B op t q hqL hqV
            have h := rpair'_step x₁ x₂ (show RPair' B op t .L .L from hLL) hVV
            simpa [hx₁, hx₂] using h

end Candidate

#print axioms isVShapeBool_iff
#print axioms all_states_reachable_le_5
#print axioms rpair_elem_V_iff
#print axioms rpair_target_V_iff
#print axioms ansTable_trichotomy
#print axioms no_instance_distinct_tables_le_3
#print axioms verify_all_states_le_5
#print axioms verify_RFull_fixed_point
#print axioms verify_rpair_eq_RFull_iff
end TreeGen
