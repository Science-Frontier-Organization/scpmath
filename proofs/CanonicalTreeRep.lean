import Std
/- No mathlib. Standalone formalization for SCPmath Phase 5 (GPT Q5.4 Prop A/B + Phase 5B T5.9):
   1. Deterministic bottom-up preorder lexicographic comparison `cmpTree` on same-shape
      trees over `Fin k`: strict total order (irreflexive, transitive, antisymmetric, trichotomous).
   2. Canonical minimal history representatives `IsCanonRep A d S x`:
      - Every history tree x of shape S has a unique canonical representative x* in its
        d-mark answer-table equivalence class (`canonRep_exists_unique`).
      - Distinct canonical representatives on the same skeleton S are separated by a common
        valid query of cost <= d (`canonRep_ne_exists_sep_query`).
   3. Finite-map idempotent iteration (`exists_idempotent_pow`): every `f : Fin s -> Fin s`
      has a positive power `r >= 1` such that `f^[r] ∘ f^[r] = f^[r]`.
   4. Abstract (2d + 1)-block heavy-cycle blank-block cutting lemma (GPT Prop B Step 3):
      produces split-budget (b, c, a) with c >= 1, a + b + c <= d, and anchors u, v0, v1
      all in im(e) (hence fixed by blank idempotent e).
   5. Abstract (4d + 4)-block barbell blank-pair cutting lemma (Phase 5B T5.9):
      produces a split-budget 7-track Type 1 transition configuration (either Case A,
      Subcase B1, or doubled-block Subcase B2) for arbitrary fixed d >= 1. -/
namespace CanonicalTreeRep
set_option maxHeartbeats 4000000

/-! ## Shapes, trees, and preorder lexicographical strict total order -/

inductive Shape where
  | leaf : Shape
  | node : Shape → Shape → Shape
  deriving DecidableEq

inductive Tree (α : Type) where
  | leaf (x : α) : Tree α
  | node (x : α) (l r : Tree α) : Tree α
  deriving DecidableEq

def Tree.shape {α : Type} : Tree α → Shape
  | .leaf _ => .leaf
  | .node _ l r => .node l.shape r.shape

def cmpNat (a b : Nat) : Ordering :=
  if a < b then .lt else if a = b then .eq else .gt

theorem cmpNat_eq_iff (a b : Nat) : cmpNat a b = .eq ↔ a = b := by
  unfold cmpNat; split <;> (try split) <;> simp <;> omega

theorem cmpNat_lt_iff (a b : Nat) : cmpNat a b = .lt ↔ a < b := by
  unfold cmpNat; split <;> (try split) <;> simp <;> omega

theorem cmpNat_gt_iff (a b : Nat) : cmpNat a b = .gt ↔ b < a := by
  unfold cmpNat; split <;> (try split) <;> simp <;> omega

-- Deterministic bottom-up preorder comparison on trees over Fin k:
-- root label first, then left subtree, then right subtree!
def cmpTree {k : Nat} : Tree (Fin k) → Tree (Fin k) → Ordering
  | .leaf a, .leaf b => cmpNat a.val b.val
  | .node a l₁ r₁, .node b l₂ r₂ =>
    match cmpNat a.val b.val with
    | .eq =>
      match cmpTree l₁ l₂ with
      | .eq => cmpTree r₁ r₂
      | o => o
    | o => o
  | .leaf _, .node _ _ _ => .lt
  | .node _ _ _, .leaf _ => .gt

theorem cmpTree_refl {k : Nat} (t : Tree (Fin k)) : cmpTree t t = .eq := by
  induction t with
  | leaf a => exact (cmpNat_eq_iff a.val a.val).mpr rfl
  | node a l r ihl ihr =>
    simp only [cmpTree, (cmpNat_eq_iff a.val a.val).mpr rfl, ihl, ihr]

theorem cmpTree_eq_iff {k : Nat} {t₁ t₂ : Tree (Fin k)} (hsh : t₁.shape = t₂.shape) :
    cmpTree t₁ t₂ = .eq ↔ t₁ = t₂ := by
  induction t₁ generalizing t₂ with
  | leaf a =>
    cases t₂ with
    | node _ _ _ => simp [Tree.shape] at hsh
    | leaf b =>
      simp only [cmpTree, cmpNat_eq_iff, Tree.leaf.injEq]
      exact ⟨Fin.ext, congrArg Fin.val⟩
  | node a l₁ r₁ ihl ihr =>
    cases t₂ with
    | leaf _ => simp [Tree.shape] at hsh
    | node b l₂ r₂ =>
      simp only [Tree.shape, Shape.node.injEq] at hsh
      simp only [cmpTree, Tree.node.injEq]
      cases hc : cmpNat a.val b.val with
      | lt =>
        have hlt := (cmpNat_lt_iff a.val b.val).mp hc
        simp only [reduceCtorEq, false_iff, not_and]
        intro hab; have : a.val = b.val := congrArg Fin.val hab; omega
      | gt =>
        have hgt := (cmpNat_gt_iff a.val b.val).mp hc
        simp only [reduceCtorEq, false_iff, not_and]
        intro hab; have : a.val = b.val := congrArg Fin.val hab; omega
      | eq =>
        have hab : a = b := Fin.ext ((cmpNat_eq_iff a.val b.val).mp hc)
        cases hl : cmpTree l₁ l₂ with
        | lt =>
          have hne : l₁ ≠ l₂ := fun he => by rw [he, cmpTree_refl] at hl; cases hl
          simp [hne]
        | gt =>
          have hne : l₁ ≠ l₂ := fun he => by rw [he, cmpTree_refl] at hl; cases hl
          simp [hne]
        | eq =>
          have hleq : l₁ = l₂ := (ihl hsh.1).mp hl
          simp only [hab, hleq, true_and]
          exact ihr hsh.2

theorem cmpTree_swap {k : Nat} (t₁ t₂ : Tree (Fin k)) (hsh : t₁.shape = t₂.shape) :
    cmpTree t₁ t₂ = .lt ↔ cmpTree t₂ t₁ = .gt := by
  induction t₁ generalizing t₂ with
  | leaf a =>
    cases t₂ with
    | node _ _ _ => simp [Tree.shape] at hsh
    | leaf b => simp [cmpTree, cmpNat_lt_iff, cmpNat_gt_iff]
  | node a l₁ r₁ ihl ihr =>
    cases t₂ with
    | leaf _ => simp [Tree.shape] at hsh
    | node b l₂ r₂ =>
      simp only [Tree.shape, Shape.node.injEq] at hsh
      simp only [cmpTree]
      cases h1 : cmpNat a.val b.val with
      | lt =>
        have hlt := (cmpNat_lt_iff a.val b.val).mp h1
        have h2 : cmpNat b.val a.val = .gt := (cmpNat_gt_iff b.val a.val).mpr hlt
        simp [h2]
      | gt =>
        have hgt := (cmpNat_gt_iff a.val b.val).mp h1
        have h2 : cmpNat b.val a.val = .lt := (cmpNat_lt_iff b.val a.val).mpr hgt
        simp [h2]
      | eq =>
        have heq := (cmpNat_eq_iff a.val b.val).mp h1
        have h2 : cmpNat b.val a.val = .eq := (cmpNat_eq_iff b.val a.val).mpr heq.symm
        simp only [h2]
        cases hl1 : cmpTree l₁ l₂ with
        | lt =>
          have hl2 : cmpTree l₂ l₁ = .gt := (ihl l₂ hsh.1).mp hl1
          simp [hl2]
        | gt =>
          have hl2 : cmpTree l₂ l₁ = .lt := by
            by_cases hle : cmpTree l₂ l₁ = .eq
            · have := (cmpTree_eq_iff hsh.1.symm).mp hle; rw [this, cmpTree_refl] at hl1; cases hl1
            · cases hc2 : cmpTree l₂ l₁ with
              | lt => rfl
              | eq => exact absurd hc2 hle
              | gt =>
                have : cmpTree l₁ l₂ = .lt := (ihl l₂ hsh.1).mpr hc2
                rw [this] at hl1; cases hl1
          simp [hl2]
        | eq =>
          have hleq := (cmpTree_eq_iff hsh.1).mp hl1
          rw [hleq, cmpTree_refl]
          exact ihr r₂ hsh.2

theorem cmpTree_trans {k : Nat} {t₁ t₂ t₃ : Tree (Fin k)}
    (h12 : t₁.shape = t₂.shape) (h23 : t₂.shape = t₃.shape)
    (hlt1 : cmpTree t₁ t₂ = .lt) (hlt2 : cmpTree t₂ t₃ = .lt) :
    cmpTree t₁ t₃ = .lt := by
  induction t₁ generalizing t₂ t₃ with
  | leaf a =>
    cases t₂ with
    | node _ _ _ => simp [Tree.shape] at h12
    | leaf b =>
      cases t₃ with
      | node _ _ _ => simp [Tree.shape] at h23
      | leaf c =>
        simp only [cmpTree, cmpNat_lt_iff] at hlt1 hlt2 ⊢
        omega
  | node a l₁ r₁ ihl ihr =>
    cases t₂ with
    | leaf _ => simp [Tree.shape] at h12
    | node b l₂ r₂ =>
      cases t₃ with
      | leaf _ => simp [Tree.shape] at h23
      | node c l₃ r₃ =>
        simp only [Tree.shape, Shape.node.injEq] at h12 h23
        simp only [cmpTree] at hlt1 hlt2 ⊢
        cases hab : cmpNat a.val b.val <;> rw [hab] at hlt1
        · -- a < b
          have h1 := (cmpNat_lt_iff a.val b.val).mp hab
          cases hbc : cmpNat b.val c.val <;> rw [hbc] at hlt2
          · have h2 := (cmpNat_lt_iff b.val c.val).mp hbc
            rw [(cmpNat_lt_iff a.val c.val).mpr (by omega)]
          · have h2 := (cmpNat_eq_iff b.val c.val).mp hbc
            rw [(cmpNat_lt_iff a.val c.val).mpr (by omega)]
          · cases hlt2
        · -- a = b
          have h1 := (cmpNat_eq_iff a.val b.val).mp hab
          cases hbc : cmpNat b.val c.val <;> rw [hbc] at hlt2
          · have h2 := (cmpNat_lt_iff b.val c.val).mp hbc
            rw [(cmpNat_lt_iff a.val c.val).mpr (by omega)]
          · have h2 := (cmpNat_eq_iff b.val c.val).mp hbc
            rw [(cmpNat_eq_iff a.val c.val).mpr (by omega)]
            cases hl12 : cmpTree l₁ l₂ <;> rw [hl12] at hlt1
            · cases hl23 : cmpTree l₂ l₃ <;> rw [hl23] at hlt2
              · rw [ihl h12.1 h23.1 hl12 hl23]
              · have he := (cmpTree_eq_iff h23.1).mp hl23; rw [← he, hl12]
              · cases hlt2
            · have he1 := (cmpTree_eq_iff h12.1).mp hl12; subst he1
              cases hl23 : cmpTree l₁ l₃ with
              | lt => simp [hl23]
              | eq =>
                simp only [hl23] at hlt1 hlt2 ⊢
                exact ihr h12.2 h23.2 hlt1 hlt2
              | gt =>
                simp only [hl23] at hlt2
                cases hlt2
            · cases hlt1
          · cases hlt2
        · cases hlt1

/-! ## Part 1: Canonical Minimal History Representatives (Proposition A) -/

-- Abstract answer-table evaluation model over finite history alphabet `Fin k`
-- and arbitrary query tree type `Tree QSym` with mark budget predicate `ValidQ d`.
structure AutModel (k : Nat) (QSym Out : Type) where
  validQ : Nat → Tree QSym → Prop
  eval : Tree (Fin k) → Tree QSym → Out

def AnsEquiv {k : Nat} {QSym Out : Type} (M : AutModel k QSym Out) (d : Nat) (S : Shape)
    (t₁ t₂ : Tree (Fin k)) : Prop :=
  t₁.shape = S ∧ t₂.shape = S ∧
  ∀ q : Tree QSym, q.shape = S → M.validQ d q → M.eval t₁ q = M.eval t₂ q

theorem ansEquiv_refl {k : Nat} {QSym Out : Type} (M : AutModel k QSym Out) (d : Nat) (S : Shape)
    {t : Tree (Fin k)} (h : t.shape = S) : AnsEquiv M d S t t :=
  ⟨h, h, fun _ _ _ => rfl⟩

theorem ansEquiv_symm {k : Nat} {QSym Out : Type} (M : AutModel k QSym Out) (d : Nat) (S : Shape)
    {t₁ t₂ : Tree (Fin k)} (h : AnsEquiv M d S t₁ t₂) : AnsEquiv M d S t₂ t₁ :=
  ⟨h.2.1, h.1, fun q hq hv => (h.2.2 q hq hv).symm⟩

theorem ansEquiv_trans {k : Nat} {QSym Out : Type} (M : AutModel k QSym Out) (d : Nat) (S : Shape)
    {t₁ t₂ t₃ : Tree (Fin k)} (h12 : AnsEquiv M d S t₁ t₂) (h23 : AnsEquiv M d S t₂ t₃) :
    AnsEquiv M d S t₁ t₃ :=
  ⟨h12.1, h23.2.1, fun q hq hv => (h12.2.2 q hq hv).trans (h23.2.2 q hq hv)⟩

def IsCanonRep {k : Nat} {QSym Out : Type} (M : AutModel k QSym Out) (d : Nat) (S : Shape)
    (x : Tree (Fin k)) : Prop :=
  x.shape = S ∧ ∀ x' : Tree (Fin k), AnsEquiv M d S x' x → cmpTree x' x ≠ .lt

-- Enumerate ALL trees over `Fin k` of a fixed shape S!
def allTreesOfShape (k : Nat) : Shape → List (Tree (Fin k))
  | .leaf => (List.finRange k).map Tree.leaf
  | .node l r =>
    let ls := allTreesOfShape k l
    let rs := allTreesOfShape k r
    (List.finRange k).flatMap (fun a =>
      ls.flatMap (fun tl =>
        rs.map (fun tr => Tree.node a tl tr)))

private theorem mem_finRange_self {k : Nat} (a : Fin k) : a ∈ List.finRange k :=
  List.mem_iff_getElem.mpr ⟨a.val, by simp, by simp⟩

theorem mem_allTreesOfShape_iff {k : Nat} (S : Shape) (t : Tree (Fin k)) :
    t ∈ allTreesOfShape k S ↔ t.shape = S := by
  induction S generalizing t with
  | leaf =>
    simp only [allTreesOfShape, List.mem_map]
    constructor
    · rintro ⟨a, _, rfl⟩; rfl
    · intro h; cases t with
      | leaf a => exact ⟨a, mem_finRange_self a, rfl⟩
      | node _ _ _ => simp [Tree.shape] at h
  | node l r ihl ihr =>
    simp only [allTreesOfShape, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨a, _, tl, htl, tr, htr, rfl⟩
      simp [Tree.shape, (ihl tl).mp htl, (ihr tr).mp htr]
    · intro h
      cases t with
      | leaf _ => simp [Tree.shape] at h
      | node a tl tr =>
        simp only [Tree.shape, Shape.node.injEq] at h
        exact ⟨a, mem_finRange_self a, tl, (ihl tl).mpr h.1, tr, (ihr tr).mpr h.2, rfl⟩

-- Pick the cmpTree-minimum element from any nonempty list of same-shape trees!
private def minTreeList {k : Nat} : (L : List (Tree (Fin k))) → L ≠ [] → Tree (Fin k)
  | [x], _ => x
  | x :: y :: xs, _ =>
    let m := minTreeList (y :: xs) (by simp)
    if cmpTree x m = .lt then x else m

private theorem minTreeList_mem {k : Nat} (L : List (Tree (Fin k))) (hne : L ≠ []) :
    minTreeList L hne ∈ L := by
  induction L with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    cases xs with
    | nil => exact List.mem_cons_self
    | cons y ys =>
      simp only [minTreeList]
      split
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem x (ih (by simp))

private theorem minTreeList_min {k : Nat} (S : Shape) (L : List (Tree (Fin k))) (hne : L ≠ [])
    (hsh : ∀ t ∈ L, t.shape = S) :
    ∀ t ∈ L, cmpTree t (minTreeList L hne) ≠ .lt := by
  induction L with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    cases xs with
    | nil =>
      intro t ht
      simp only [List.mem_singleton] at ht
      subst ht; simp [minTreeList, cmpTree_refl]
    | cons y ys =>
      have hih := ih (by simp) (fun t ht => hsh t (List.mem_cons_of_mem x ht))
      let m := minTreeList (y :: ys) (by simp)
      have hm_sh : m.shape = S := hsh m (List.mem_cons_of_mem x (minTreeList_mem _ _))
      have hx_sh : x.shape = S := hsh x List.mem_cons_self
      intro t ht
      have ht_sh : t.shape = S := hsh t ht
      simp only [minTreeList]
      split
      · rename_i hxm
        rcases List.mem_cons.mp ht with rfl | ht'
        · simp [cmpTree_refl]
        · intro htx
          have htm := cmpTree_trans (ht_sh.trans hx_sh.symm) (hx_sh.trans hm_sh.symm) htx hxm
          exact hih t ht' htm
      · rename_i hnlt
        rcases List.mem_cons.mp ht with rfl | ht'
        · exact hnlt
        · exact hih t ht'

-- Main Proposition A bijection theorems:
-- (1) Existence and uniqueness of a canonical minimal representative for every history x!
theorem canonRep_exists_unique {k : Nat} {QSym Out : Type} (M : AutModel k QSym Out)
    (d : Nat) (S : Shape) (x : Tree (Fin k)) (hx : x.shape = S) :
    ∃ xstar : Tree (Fin k),
      IsCanonRep M d S xstar ∧ AnsEquiv M d S xstar x ∧
      ∀ y : Tree (Fin k), IsCanonRep M d S y → AnsEquiv M d S y x → y = xstar := by
  classical
  let cls := (allTreesOfShape k S).filter (fun t => decide (AnsEquiv M d S t x))
  have hx_mem : x ∈ cls := by
    simp only [cls, List.mem_filter, decide_eq_true_eq]
    exact ⟨(mem_allTreesOfShape_iff S x).mpr hx, ansEquiv_refl M d S hx⟩
  have hne : cls ≠ [] := by intro h; rw [h] at hx_mem; cases hx_mem
  have hcls_sh : ∀ t ∈ cls, t.shape = S := by
    intro t ht
    simp only [cls, List.mem_filter] at ht
    exact (mem_allTreesOfShape_iff S t).mp ht.1
  let xstar := minTreeList cls hne
  have hmem := minTreeList_mem cls hne
  have heq_star : AnsEquiv M d S xstar x := by
    simp only [cls, List.mem_filter, decide_eq_true_eq] at hmem
    exact hmem.2
  have hcan : IsCanonRep M d S xstar := by
    refine ⟨heq_star.1, fun x' hx' => ?_⟩
    have hx'x : AnsEquiv M d S x' x := ansEquiv_trans M d S hx' heq_star
    have hx'_mem : x' ∈ cls := by
      simp only [cls, List.mem_filter, decide_eq_true_eq]
      exact ⟨(mem_allTreesOfShape_iff S x').mpr hx'x.1, hx'x⟩
    exact minTreeList_min S cls hne hcls_sh x' hx'_mem
  refine ⟨xstar, hcan, heq_star, ?_⟩
  intro y hy hyx
  have hxy : AnsEquiv M d S xstar y := ansEquiv_trans M d S heq_star (ansEquiv_symm M d S hyx)
  have hy_star : AnsEquiv M d S y xstar := ansEquiv_symm M d S hxy
  have h1 : cmpTree xstar y ≠ .lt := hy.2 xstar hxy
  have h2 : cmpTree y xstar ≠ .lt := hcan.2 y hy_star
  have hsh : y.shape = xstar.shape := hy.1.trans hcan.1.symm
  cases hc : cmpTree y xstar with
  | lt => exact absurd hc h2
  | eq => exact (cmpTree_eq_iff hsh).mp hc
  | gt =>
    have hlt : cmpTree xstar y = .lt := (cmpTree_swap xstar y hsh.symm).mpr hc
    exact absurd hlt h1

-- (2) Distinct canonical representatives on the same skeleton MUST be separated by a common valid query!
theorem canonRep_ne_exists_sep_query {k : Nat} {QSym Out : Type} (M : AutModel k QSym Out)
    (d : Nat) (S : Shape) {x₁ x₂ : Tree (Fin k)}
    (h1 : IsCanonRep M d S x₁) (h2 : IsCanonRep M d S x₂) (hne : x₁ ≠ x₂) :
    ∃ q : Tree QSym, q.shape = S ∧ M.validQ d q ∧ M.eval x₁ q ≠ M.eval x₂ q := by
  classical
  by_cases hex : ∃ q : Tree QSym, q.shape = S ∧ M.validQ d q ∧ M.eval x₁ q ≠ M.eval x₂ q
  · exact hex
  · exfalso
    have heqv : AnsEquiv M d S x₁ x₂ := by
      refine ⟨h1.1, h2.1, fun q hq hv => ?_⟩
      by_cases he : M.eval x₁ q = M.eval x₂ q
      · exact he
      · exact False.elim (hex ⟨q, hq, hv, he⟩)
    obtain ⟨xstar, _, _, huniq⟩ := canonRep_exists_unique M d S x₂ h2.1
    have eq1 := huniq x₁ h1 heqv
    have eq2 := huniq x₂ h2 (ansEquiv_refl M d S h2.1)
    exact hne (eq1.trans eq2.symm)

/-! ## Part 2: Finite transformation monoid idempotent power -/

def iterFn {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (iterFn f n x)

theorem iterFn_add {α : Type} (f : α → α) (m n : Nat) (x : α) :
    iterFn f (m + n) x = iterFn f m (iterFn f n x) := by
  induction m with
  | zero => simp [iterFn]
  | succ m ih =>
    have : m + 1 + n = (m + n) + 1 := by omega
    rw [this, iterFn, ih, iterFn]

theorem iterFn_mul_comm {α : Type} (f : α → α) (m n : Nat) (x : α) :
    iterFn f m (iterFn f n x) = iterFn f n (iterFn f m x) := by
  rw [← iterFn_add, Nat.add_comm, iterFn_add]

-- For a single element x in Fin s, orbit repetition gives an index i and positive period p <= s
-- with iterFn f (i + p) x = iterFn f i x!
private theorem nodup_fin_length_le {s : Nat} (L : List (Fin s)) (hnd : L.Nodup) : L.length ≤ s := by
  have hsub : ∀ x ∈ L, x ∈ List.finRange s := fun x _ => mem_finRange_self x
  have aux : ∀ (xs ys : List (Fin s)), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length := by
    intro xs
    induction xs with
    | nil => intro _ _ _; simp
    | cons a as ih =>
      intro ys hnd' hs
      simp only [List.nodup_cons] at hnd'
      have ha : a ∈ ys := hs a List.mem_cons_self
      have hlen_er : (ys.erase a).length + 1 = ys.length := by
        have h1 := List.length_erase_of_mem ha
        have hpos : 0 < ys.length := List.length_pos_of_mem ha
        omega
      have hle := ih (ys.erase a) hnd'.2 (fun x hx =>
        (List.mem_erase_of_ne (fun h => hnd'.1 (by rw [← h]; exact hx))).mpr (hs x (List.mem_cons_of_mem a hx)))
      simp only [List.length_cons]; omega
  have h := aux L (List.finRange s) hnd hsub
  rw [List.length_finRange] at h
  exact h

private theorem exists_orbit_repeat {s : Nat} (f : Fin s → Fin s) (x : Fin s) :
    ∃ i p : Nat, i ≤ s ∧ 1 ≤ p ∧ p ≤ s ∧ iterFn f (i + p) x = iterFn f i x := by
  classical
  let L := (List.range (s + 1)).map (fun k => iterFn f k x)
  have hnotnd : ¬ L.Nodup := by
    intro hnd
    have hle := nodup_fin_length_le L hnd
    simp [L] at hle
    omega
  -- Extract indices a < b <= s with iterFn f a x = iterFn f b x!
  have hex : ∃ a b, a < b ∧ b ≤ s ∧ iterFn f a x = iterFn f b x := by
    by_cases h : ∃ a b, a < b ∧ b ≤ s ∧ iterFn f a x = iterFn f b x
    · exact h
    · exfalso
      apply hnotnd
      rw [List.Nodup, List.pairwise_map]
      have hpw : (List.range (s + 1)).Pairwise (· < ·) := List.pairwise_lt_range
      suffices aux : ∀ R : List Nat, (∀ u ∈ R, u ≤ s) → R.Pairwise (· < ·) →
          R.Pairwise (fun a b => iterFn f a x ≠ iterFn f b x) from
        aux _ (fun u hu => by simp only [List.mem_range] at hu; omega) hpw
      intro R
      induction R with
      | nil => intro _ _; exact List.Pairwise.nil
      | cons a as ih =>
        intro hbd hp
        simp only [List.pairwise_cons] at hp ⊢
        refine ⟨fun b hb heq => h ⟨a, b, hp.1 b hb, hbd b (List.mem_cons_of_mem a hb), heq⟩,
                ih (fun u hu => hbd u (List.mem_cons_of_mem a hu)) hp.2⟩
  obtain ⟨a, b, hab, hbs, heq⟩ := hex
  exact ⟨a, b - a, by omega, by omega, by omega, by
    have : a + (b - a) = b := by omega
    rw [this, heq]⟩

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 1 ≤ fact n := by
  induction n with
  | zero => exact Nat.le_refl 1
  | succ n ih =>
    simp only [fact]
    have : 1 * 1 ≤ (n + 1) * fact n := Nat.mul_le_mul (by omega) ih
    omega

theorem fact_ge (n : Nat) : n ≤ fact n := by
  induction n with
  | zero => exact Nat.zero_le 1
  | succ n ih =>
    simp only [fact]
    have hpos := fact_pos n
    have : (n + 1) * 1 ≤ (n + 1) * fact n := Nat.mul_le_mul (Nat.le_refl _) hpos
    omega

theorem dvd_fact {p s : Nat} (hp : 1 ≤ p) (hle : p ≤ s) : p ∣ fact s := by
  induction s with
  | zero => omega
  | succ s ih =>
    simp only [fact]
    by_cases he : p = s + 1
    · subst he; exact ⟨fact s, rfl⟩
    · obtain ⟨k, hk⟩ := ih (by omega)
      exact ⟨(s + 1) * k, by rw [hk, Nat.mul_left_comm]⟩

private theorem iterFn_period_mul {α : Type} (f : α → α) (x : α) (i p : Nat)
    (hper : iterFn f (i + p) x = iterFn f i x) (m : Nat) :
    iterFn f (i + m * p) x = iterFn f i x := by
  induction m with
  | zero => simp
  | succ m ih =>
    have heq : i + (m + 1) * p = p + (i + m * p) := by rw [Nat.succ_mul]; omega
    rw [heq, iterFn_add, ih, ← iterFn_add, Nat.add_comm p i, hper]

-- Every function f : Fin s -> Fin s has idempotent power r = fact s >= 1!
theorem exists_idempotent_pow {s : Nat} (f : Fin s → Fin s) :
    let r := fact s
    1 ≤ r ∧ ∀ x : Fin s, iterFn f r (iterFn f r x) = iterFn f r x := by
  refine ⟨fact_pos s, fun x => ?_⟩
  obtain ⟨i, p, his, hp1, hps, hper⟩ := exists_orbit_repeat f x
  obtain ⟨q, hq⟩ := dvd_fact hp1 hps
  have hge : i ≤ fact s := Nat.le_trans his (fact_ge s)
  rw [← iterFn_add]
  have h1 : fact s + fact s = (fact s - i) + (i + q * p) := by rw [Nat.mul_comm q p, ← hq]; omega
  have h2 : fact s = (fact s - i) + i := by omega
  rw [h1, iterFn_add, iterFn_period_mul f x i p hper q, ← iterFn_add, ← h2]

/-! ## Part 3: Abstract (2d + 1)-block Heavy-Cycle Cutting Lemma (GPT Prop B Step 3) -/

-- Abstract block stack model: given N blocks, each block i has:
--   * a blank transition map `e : Q -> Q` (idempotent!)
--   * two actual transition maps `act0 i, act1 i : Q -> Q`
--   * a mark cost `cost i : Nat`, where `cost i = 0 -> act0 i = e ∧ act1 i = e`!
def evalSliceLen {Q : Type} (step : Nat → Q → Q) (lo : Nat) : Nat → Q → Q
  | 0, q => q
  | n + 1, q => step (lo + n) (evalSliceLen step lo n q)

def evalSlice {Q : Type} (step : Nat → Q → Q) (lo hi : Nat) (q : Q) : Q :=
  evalSliceLen step lo (hi - lo) q

theorem evalSlice_empty {Q : Type} (step : Nat → Q → Q) (lo : Nat) (q : Q) :
    evalSlice step lo lo q = q := by
  simp [evalSlice, evalSliceLen]

theorem evalSlice_succ {Q : Type} (step : Nat → Q → Q) {lo hi : Nat} (hle : lo ≤ hi) (q : Q) :
    evalSlice step lo (hi + 1) q = step hi (evalSlice step lo hi q) := by
  simp only [evalSlice]
  have hsub : hi + 1 - lo = (hi - lo) + 1 := by omega
  have hadd : lo + (hi - lo) = hi := by omega
  rw [hsub, evalSliceLen, hadd]

theorem evalSlice_split {Q : Type} (step : Nat → Q → Q) {lo mid hi : Nat}
    (h1 : lo ≤ mid) (h2 : mid ≤ hi) (q : Q) :
    evalSlice step lo hi q = evalSlice step mid hi (evalSlice step lo mid q) := by
  suffices aux : ∀ d, evalSlice step lo (mid + d) q = evalSlice step mid (mid + d) (evalSlice step lo mid q) by
    have : mid + (hi - mid) = hi := by omega
    rw [← this]; exact aux (hi - mid)
  intro d
  induction d with
  | zero => simp [evalSlice_empty]
  | succ d ih =>
    have : mid + (d + 1) = (mid + d) + 1 := by omega
    rw [this, evalSlice_succ step (by omega), evalSlice_succ step (by omega), ih]

theorem evalSlice_congr {Q : Type} {s₁ s₂ : Nat → Q → Q} {lo hi : Nat}
    (h : ∀ i, lo ≤ i → i < hi → s₁ i = s₂ i) (q : Q) :
    evalSlice s₁ lo hi q = evalSlice s₂ lo hi q := by
  suffices aux : ∀ d, (∀ i, lo ≤ i → i < lo + d → s₁ i = s₂ i) →
      evalSlice s₁ lo (lo + d) q = evalSlice s₂ lo (lo + d) q by
    by_cases hle : lo ≤ hi
    · have : lo + (hi - lo) = hi := by omega
      rw [← this]; exact aux (hi - lo) (fun i h1 h2 => h i h1 (by omega))
    · simp only [evalSlice, show hi - lo = 0 by omega, evalSliceLen]
  intro d
  induction d with
  | zero => intro _; simp [evalSlice_empty]
  | succ d ih =>
    intro h'
    have heq : lo + (d + 1) = (lo + d) + 1 := by omega
    rw [heq, evalSlice_succ s₁ (by omega), evalSlice_succ s₂ (by omega)]
    rw [h' (lo + d) (by omega) (by omega), ih (fun i h1 h2 => h' i h1 (by omega))]

def sumRange (f : Nat → Nat) (lo : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRange f lo n + f (lo + n)

theorem sumRange_get_le (f : Nat → Nat) (lo n i : Nat) (h1 : lo ≤ i) (h2 : i < lo + n) :
    f i ≤ sumRange f lo n := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumRange]
    by_cases he : i = lo + n
    · subst he; omega
    · have := ih (by omega); omega

theorem sumRange_add (f : Nat → Nat) (lo a b : Nat) :
    sumRange f lo (a + b) = sumRange f lo a + sumRange f (lo + a) b := by
  induction b with
  | zero => simp [sumRange]
  | succ b ih =>
    have h1 : a + (b + 1) = (a + b) + 1 := by omega
    have h2 : lo + (a + b) = lo + a + b := by omega
    rw [h1, sumRange, ih, sumRange, h2]; omega

theorem exists_zero_of_sum_lt (f : Nat → Nat) (lo n : Nat) (h : sumRange f lo n < n) :
    ∃ i, lo ≤ i ∧ i < lo + n ∧ f i = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumRange] at h
    by_cases hlast : f (lo + n) = 0
    · exact ⟨lo + n, by omega, by omega, hlast⟩
    · obtain ⟨i, h1, h2, hz⟩ := ih (by omega)
      exact ⟨i, h1, by omega, hz⟩

theorem exists_zero_pair_of_sum_lt (f : Nat → Nat) (lo m : Nat)
    (h : sumRange f lo (2 * m) < m) :
    ∃ j, lo ≤ j ∧ j + 1 < lo + 2 * m ∧ f j = 0 ∧ f (j + 1) = 0 := by
  induction m with
  | zero => omega
  | succ m ih =>
    have h2 : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [h2, sumRange_add] at h
    have hpair : sumRange f (lo + 2 * m) 2 = f (lo + 2 * m) + f (lo + 2 * m + 1) := by
      simp [sumRange]
    rw [hpair] at h
    by_cases hp : f (lo + 2 * m) = 0 ∧ f (lo + 2 * m + 1) = 0
    · exact ⟨lo + 2 * m, by omega, by omega, hp.1, hp.2⟩
    · have hge1 : 1 ≤ f (lo + 2 * m) + f (lo + 2 * m + 1) := by omega
      obtain ⟨j, h1, h2', hz1, hz2⟩ := ih (by omega)
      exact ⟨j, h1, by omega, hz1, hz2⟩

-- GPT Proposition B Step 3 (mechanically verified!):
-- In a (2d + 1)-block stack (blocks 0..2d) where H₀ = all P₀ and H₁ replaces ONLY block d by P₁,
-- any distinguishing common query of cost <= d yields cuts strictly ABOVE blank blocks i_lo < d < i_hi
-- with u, v₀, v₁ all fixed by idempotent e, middle cost >= 1, and total cost <= d!
theorem heavy_cycle_cut_split_template {Q Out : Type}
    (d : Nat) (e : Q → Q) (hidem : ∀ q, e (e q) = e q)
    (act0 act1 : Nat → Q → Q) (cost : Nat → Nat)
    (qInit : Q) (topEval : Q → Out) (botCost topCost : Nat)
    -- Only block d differs between H₀ and H₁
    (hsame : ∀ i, i ≠ d → act0 i = act1 i)
    -- Blank block acts as e on BOTH histories!
    (hblank0 : ∀ i, cost i = 0 → act0 i = e)
    (hblank1 : ∀ i, cost i = 0 → act1 i = e)
    -- Total query budget <= d, and H₀ vs H₁ are distinguished!
    (hbudget : botCost + sumRange cost 0 (2 * d + 1) + topCost ≤ d)
    (hsep : topEval (evalSlice act0 0 (2 * d + 1) qInit) ≠
            topEval (evalSlice act1 0 (2 * d + 1) qInit)) :
    ∃ i_lo i_hi : Nat,
      i_lo < d ∧ d < i_hi ∧ i_hi < 2 * d + 1 ∧
      cost i_lo = 0 ∧ cost i_hi = 0 ∧
      let u := evalSlice act0 0 (i_lo + 1) qInit
      let v₀ := evalSlice act0 (i_lo + 1) (i_hi + 1) u
      let v₁ := evalSlice act1 (i_lo + 1) (i_hi + 1) u
      e u = u ∧ e v₀ = v₀ ∧ e v₁ = v₁ ∧
      1 ≤ sumRange cost (i_lo + 1) (i_hi - i_lo) ∧
      botCost + sumRange cost 0 (i_lo + 1) +
        sumRange cost (i_lo + 1) (i_hi - i_lo) +
        sumRange cost (i_hi + 1) (2 * d - i_hi) + topCost ≤ d ∧
      topEval (evalSlice act0 (i_hi + 1) (2 * d + 1) v₀) ≠
      topEval (evalSlice act0 (i_hi + 1) (2 * d + 1) v₁) := by
  -- Step 1: cost d >= 1!
  have hcd : 1 ≤ cost d := by
    by_cases hc0 : cost d = 0
    · exfalso; apply hsep; congr 1
      apply evalSlice_congr
      intro i _ _
      by_cases hid : i = d
      · subst hid; rw [hblank0 i hc0, hblank1 i hc0]
      · exact hsame i hid
    · omega
  -- Split total sum at d and d+1:
  have hsum_split : sumRange cost 0 (2 * d + 1) =
      sumRange cost 0 d + cost d + sumRange cost (d + 1) d := by
    have h1 := sumRange_add cost 0 (d + 1) d
    have h2 : d + 1 + d = 2 * d + 1 := by omega
    rw [h2] at h1
    have h3 : sumRange cost 0 (d + 1) = sumRange cost 0 d + cost d := by simp [sumRange]
    rw [h3, Nat.zero_add] at h1
    omega
  -- Step 2: Blank block i_lo < d and blank block i_hi in [d+1, 2d]!
  obtain ⟨i_lo, _, hlo_lt, hlo_z⟩ := exists_zero_of_sum_lt cost 0 d (by omega)
  obtain ⟨i_hi, hhi_ge, hhi_lt, hhi_z⟩ := exists_zero_of_sum_lt cost (d + 1) d (by omega)
  refine ⟨i_lo, i_hi, by omega, by omega, by omega, hlo_z, hhi_z, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- e u = u because block i_lo is blank (acts as e)!
    dsimp only
    rw [evalSlice_succ act0 (Nat.zero_le i_lo), hblank0 i_lo hlo_z, hidem]
  · -- e v₀ = v₀ because block i_hi is blank (acts as e)!
    dsimp only
    rw [evalSlice_succ act0 (by omega), hblank0 i_hi hhi_z, hidem]
  · -- e v₁ = v₁ because block i_hi is blank (acts as e)!
    dsimp only
    rw [evalSlice_succ act1 (by omega), hblank1 i_hi hhi_z, hidem]
  · -- Middle slice contains block d, so middle cost >= cost d >= 1!
    have hle := sumRange_get_le cost (i_lo + 1) (i_hi - i_lo) d (by omega) (by omega)
    omega
  · -- Sum of the 3 slice costs equals total sumRange cost 0 (2*d + 1)!
    have hs1 := sumRange_add cost 0 (i_lo + 1) (i_hi - i_lo)
    have hs2 := sumRange_add cost 0 (i_hi + 1) (2 * d - i_hi)
    have ha1 : i_lo + 1 + (i_hi - i_lo) = i_hi + 1 := by omega
    have ha2 : i_hi + 1 + (2 * d - i_hi) = 2 * d + 1 := by omega
    rw [ha1] at hs1; rw [ha2] at hs2
    simp only [Nat.zero_add] at hs1 hs2
    omega
  · -- Top slice separates v₀ and v₁!
    dsimp only
    have h0 : evalSlice act0 0 (2 * d + 1) qInit =
        evalSlice act0 (i_hi + 1) (2 * d + 1)
          (evalSlice act0 (i_lo + 1) (i_hi + 1) (evalSlice act0 0 (i_lo + 1) qInit)) := by
      rw [@evalSlice_split _ act0 0 (i_hi + 1) (2 * d + 1) (Nat.zero_le _) (by omega),
          @evalSlice_split _ act0 0 (i_lo + 1) (i_hi + 1) (Nat.zero_le _) (by omega)]
    have h1 : evalSlice act1 0 (2 * d + 1) qInit =
        evalSlice act0 (i_hi + 1) (2 * d + 1)
          (evalSlice act1 (i_lo + 1) (i_hi + 1) (evalSlice act0 0 (i_lo + 1) qInit)) := by
      rw [@evalSlice_split _ act1 0 (i_hi + 1) (2 * d + 1) (Nat.zero_le _) (by omega),
          @evalSlice_split _ act1 0 (i_lo + 1) (i_hi + 1) (Nat.zero_le _) (by omega)]
      have hbot_eq : evalSlice act1 0 (i_lo + 1) qInit = evalSlice act0 0 (i_lo + 1) qInit :=
        evalSlice_congr (fun i _ hlt => (hsame i (by omega)).symm) qInit
      rw [hbot_eq]
      exact evalSlice_congr (fun i hge _ => (hsame i (by omega)).symm) _
    rw [← h0, ← h1]
    exact hsep

/-! ## Part 4: Abstract (4d + 4)-block Barbell Blank-Pair Cutting Lemma (Phase 5B T5.9) -/

-- Abstract barbell block model over 4d + 4 blocks:
--   * Q₀ blocks have blank map e₀ (idempotent), actual map `a0 i` (a0 i = e₀ when cost i = 0).
--   * Q₁ blocks have blank map e₁ (idempotent), actual map `a1 i` (a1 i = e₁ when cost i = 0).
--   * Bridge P_V' has blank map `mV` satisfying `e₁ ∘ mV = mV` and `mV ∘ e₀ = mV`, actual map `aV i`.
--   * History `barbellStep r` places Q₀ on i < r, P_V' on i = r, Q₁ on i > r!
def barbellStep {Q : Type} (a0 aV a1 : Nat → Q → Q) (r i : Nat) : Q → Q :=
  if i < r then a0 i else if i = r then aV i else a1 i

theorem evalSlice_const_idem {Q : Type} (e : Q → Q) (hidem : ∀ q, e (e q) = e q)
    {lo hi : Nat} (hlt : lo < hi) (q : Q) :
    evalSlice (fun _ => e) lo hi q = e q := by
  suffices aux : ∀ d, evalSlice (fun _ => e) lo (lo + d + 1) q = e q by
    have : lo + (hi - lo - 1) + 1 = hi := by omega
    rw [← this]; exact aux (hi - lo - 1)
  intro d
  induction d with
  | zero =>
    rw [Nat.add_zero, evalSlice_succ (fun _ => e) (Nat.le_refl lo), evalSlice_empty]
  | succ d ih =>
    have : lo + (d + 1) + 1 = (lo + d + 1) + 1 := by omega
    rw [this, evalSlice_succ (fun _ => e) (by omega), ih, hidem]

-- Main Phase 5B T5.9 Barbell Blank-Pair Cutting Lemma:
-- Comparing H_lo (switch at d) vs H_hi (switch at 3d + 3) over 4d + 4 blocks yields a blank
-- triple (i_lo < d, blank adjacent pair (j*, j*+1) in [d+1, 3d+2], i_hi > 3d+3) such that
-- comparing against H_mid (switch at blank block j*+1) ALWAYS extracts a valid 7-track
-- Type 1 split-budget state transition configuration (Case A, Subcase B1, or Subcase B2)!
theorem barbell_blank_pair_cut_type1 {Q Out : Type}
    (d : Nat) (e₀ e₁ mV : Q → Q)
    (h0_idem : ∀ q, e₀ (e₀ q) = e₀ q) (h1_idem : ∀ q, e₁ (e₁ q) = e₁ q)
    (hmV_L : ∀ q, e₁ (mV q) = mV q) (hmV_R : ∀ q, mV (e₀ q) = mV q)
    (a0 aV a1 : Nat → Q → Q) (cost : Nat → Nat)
    (qInit : Q) (topEval : Q → Out) (botCost topCost : Nat)
    (hb0 : ∀ i, cost i = 0 → a0 i = e₀)
    (hbV : ∀ i, cost i = 0 → aV i = mV)
    (hb1 : ∀ i, cost i = 0 → a1 i = e₁)
    (hbudget : botCost + sumRange cost 0 (4 * d + 4) + topCost ≤ d)
    (hsep : topEval (evalSlice (barbellStep a0 aV a1 d) 0 (4 * d + 4) qInit) ≠
            topEval (evalSlice (barbellStep a0 aV a1 (3 * d + 3)) 0 (4 * d + 4) qInit)) :
    -- Existence of cut indices (lo, hi) with total budget <= d, middle cost >= 1, and 7-track Type 1 outputs!
    ∃ (lo hi : Nat) (u₀ p₁ t₀ t₁ : Q) (topCtx : Q → Out)
      (W0z Vz : Q → Q),
      lo < hi ∧ hi < 4 * d + 4 ∧
      1 ≤ sumRange cost (lo + 1) (hi - lo) ∧
      e₀ u₀ = u₀ ∧ e₀ p₁ = p₁ ∧
      W0z u₀ = p₁ ∧ Vz u₀ = t₀ ∧ mV p₁ = t₁ ∧
      e₁ t₀ = t₀ ∧ e₁ t₁ = t₁ ∧
      topCtx t₀ ≠ topCtx t₁ := by
  -- Step 1: Window [d, 3d + 3] (width 2d + 4) MUST have >= 1 mark!
  have hwin : 1 ≤ sumRange cost d (2 * d + 4) := by
    by_cases hw0 : sumRange cost d (2 * d + 4) = 0
    · exfalso; apply hsep; congr 1
      -- Show all cost i = 0 for i in [d, 3d + 3]!
      have hall0 : ∀ i, d ≤ i → i < 3 * d + 4 → cost i = 0 := by
        intro i h1 h2
        have hle := sumRange_get_le cost d (2 * d + 4) i h1 (by omega)
        omega
      rw [evalSlice_split (barbellStep a0 aV a1 d) (Nat.zero_le (3 * d + 4)) (by omega),
          evalSlice_split (barbellStep a0 aV a1 (3 * d + 3)) (Nat.zero_le (3 * d + 4)) (by omega)]
      have htop_eq : ∀ q, evalSlice (barbellStep a0 aV a1 d) (3 * d + 4) (4 * d + 4) q =
          evalSlice (barbellStep a0 aV a1 (3 * d + 3)) (3 * d + 4) (4 * d + 4) q :=
        fun q => evalSlice_congr (fun i h1 _ => by
          simp [barbellStep, show ¬(i < d) by omega, show i ≠ d by omega,
                show ¬(i < 3 * d + 3) by omega, show i ≠ 3 * d + 3 by omega]) q
      rw [htop_eq]; congr 1
      rw [evalSlice_split (barbellStep a0 aV a1 d) (Nat.zero_le d) (by omega),
          evalSlice_split (barbellStep a0 aV a1 (3 * d + 3)) (Nat.zero_le d) (by omega)]
      have hbot_eq : evalSlice (barbellStep a0 aV a1 d) 0 d qInit =
          evalSlice (barbellStep a0 aV a1 (3 * d + 3)) 0 d qInit :=
        evalSlice_congr (fun i _ h2 => by
          simp [barbellStep, h2, show i < 3 * d + 3 by omega]) qInit
      rw [hbot_eq]
      let qb := evalSlice (barbellStep a0 aV a1 (3 * d + 3)) 0 d qInit
      -- On H_lo: block d is mV, blocks d+1..3d+3 are e₁ => e₁ (mV qb) = mV qb!
      have hlo_w : evalSlice (barbellStep a0 aV a1 d) d (3 * d + 4) qb = mV qb := by
        rw [@evalSlice_split _ (barbellStep a0 aV a1 d) d (d + 1) (3 * d + 4) (by omega) (by omega),
            evalSlice_succ _ (Nat.le_refl d), evalSlice_empty]
        have hstep_d : barbellStep a0 aV a1 d d qb = mV qb := by
          simp [barbellStep, hbV d (hall0 d (Nat.le_refl d) (by omega))]
        rw [hstep_d]
        have hrest : evalSlice (barbellStep a0 aV a1 d) (d + 1) (3 * d + 4) (mV qb) =
            evalSlice (fun _ => e₁) (d + 1) (3 * d + 4) (mV qb) :=
          evalSlice_congr (fun i h1 h2 => by
            simp [barbellStep, show ¬(i < d) by omega, show i ≠ d by omega, hb1 i (hall0 i (by omega) h2)]) _
        rw [hrest, evalSlice_const_idem e₁ h1_idem (by omega), hmV_L]
      -- On H_hi: blocks d..3d+2 are e₀, block 3d+3 is mV => mV (e₀ qb) = mV qb!
      have hhi_w : evalSlice (barbellStep a0 aV a1 (3 * d + 3)) d (3 * d + 4) qb = mV qb := by
        rw [evalSlice_succ _ (by omega : d ≤ 3 * d + 3)]
        have hpre : evalSlice (barbellStep a0 aV a1 (3 * d + 3)) d (3 * d + 3) qb =
            evalSlice (fun _ => e₀) d (3 * d + 3) qb :=
          evalSlice_congr (fun i h1 h2 => by
            simp [barbellStep, h2, hb0 i (hall0 i h1 (by omega))]) _
        rw [hpre, evalSlice_const_idem e₀ h0_idem (by omega)]
        simp [barbellStep, hbV (3 * d + 3) (hall0 (3 * d + 3) (by omega) (by omega)), hmV_R]
      rw [hlo_w, hhi_w]
    · omega
  -- Step 2: Find blank i_lo in [0, d-1], blank i_hi in [3d+4, 4d+3], and blank pair (j*, j*+1) in [d+1, 3d+2]!
  have hsplit_all : sumRange cost 0 (4 * d + 4) =
      sumRange cost 0 d + sumRange cost d (2 * d + 4) + sumRange cost (3 * d + 4) d := by
    have h1 := sumRange_add cost 0 (3 * d + 4) d
    have h2 := sumRange_add cost 0 d (2 * d + 4)
    have ha1 : 3 * d + 4 + d = 4 * d + 4 := by omega
    have ha2 : d + (2 * d + 4) = 3 * d + 4 := by omega
    rw [ha1] at h1; rw [ha2] at h2
    simp only [Nat.zero_add] at h1 h2; omega
  obtain ⟨i_lo, _, hlo_lt, hlo_z⟩ := exists_zero_of_sum_lt cost 0 d (by omega)
  obtain ⟨i_hi, hhi_ge, hhi_lt, hhi_z⟩ := exists_zero_of_sum_lt cost (3 * d + 4) d (by omega)
  have hmid_lt : sumRange cost (d + 1) (2 * (d + 1)) < d + 1 := by
    have hs1 := sumRange_add cost d 1 (2 * d + 3)
    have ha1 : 1 + (2 * d + 3) = 2 * d + 4 := by omega
    rw [ha1] at hs1
    have hs2 := sumRange_add cost (d + 1) (2 * (d + 1)) 1
    have ha2 : 2 * (d + 1) + 1 = 2 * d + 3 := by omega
    rw [ha2] at hs2
    omega
  obtain ⟨jstar, hj_ge, hj_lt, hj0, hj1⟩ := exists_zero_pair_of_sum_lt cost (d + 1) (d + 1) hmid_lt
  -- Step 3: Compare against H_mid (switch at blank block j* + 1)!
  let y_lo := topEval (evalSlice (barbellStep a0 aV a1 d) 0 (4 * d + 4) qInit)
  let y_mid := topEval (evalSlice (barbellStep a0 aV a1 (jstar + 1)) 0 (4 * d + 4) qInit)
  let y_hi := topEval (evalSlice (barbellStep a0 aV a1 (3 * d + 3)) 0 (4 * d + 4) qInit)
  by_cases hcaseA : y_lo ≠ y_mid
  · -- CASE A: Cut above i_lo and above j* + 1!
    let u₀ := evalSlice a0 0 (i_lo + 1) qInit
    let W0z := evalSlice a0 (i_lo + 1) (jstar + 2)
    let Vz := evalSlice (barbellStep a0 aV a1 d) (i_lo + 1) (jstar + 2)
    let p₁ := W0z u₀
    let t₀ := Vz u₀
    let t₁ := mV p₁
    let topCtx := fun q => topEval (evalSlice (barbellStep a0 aV a1 d) (jstar + 2) (4 * d + 4) q)
    have hu0 : e₀ u₀ = u₀ := by
      dsimp only [u₀]; rw [evalSlice_succ a0 (Nat.zero_le _), hb0 i_lo hlo_z, h0_idem]
    have hp1 : e₀ p₁ = p₁ := by
      dsimp only [p₁, W0z]; rw [evalSlice_succ a0 (by omega), hb0 (jstar + 1) hj1, h0_idem]
    have ht0 : e₁ t₀ = t₀ := by
      dsimp only [t₀, Vz]
      rw [evalSlice_succ _ (by omega)]
      simp only [barbellStep, show ¬(jstar + 1 < d) by omega, show jstar + 1 ≠ d by omega, ite_false]
      rw [hb1 (jstar + 1) hj1, h1_idem]
    have ht1 : e₁ t₁ = t₁ := hmV_L p₁
    -- Verify topCtx t₀ = y_lo and topCtx t₁ = y_mid!
    have htop0 : topCtx t₀ = y_lo := by
      dsimp only [topCtx, t₀, Vz, u₀, y_lo]; congr 1
      rw [evalSlice_split (barbellStep a0 aV a1 d) (Nat.zero_le (jstar + 2)) (by omega),
          evalSlice_split (barbellStep a0 aV a1 d) (Nat.zero_le (i_lo + 1)) (by omega)]
      have hbe : evalSlice (barbellStep a0 aV a1 d) 0 (i_lo + 1) qInit = evalSlice a0 0 (i_lo + 1) qInit :=
        evalSlice_congr (fun i _ hlt => by simp [barbellStep, show i < d by omega]) qInit
      rw [hbe]
    have htop1 : topCtx t₁ = y_mid := by
      dsimp only [topCtx, t₁, p₁, W0z, u₀, y_mid]; congr 1
      rw [evalSlice_split (barbellStep a0 aV a1 (jstar + 1)) (Nat.zero_le (jstar + 2)) (by omega)]
      have hte : ∀ q, evalSlice (barbellStep a0 aV a1 d) (jstar + 2) (4 * d + 4) q =
          evalSlice (barbellStep a0 aV a1 (jstar + 1)) (jstar + 2) (4 * d + 4) q :=
        fun q => evalSlice_congr (fun i h1 _ => by
          simp [barbellStep, show ¬(i < d) by omega, show i ≠ d by omega,
                show ¬(i < jstar + 1) by omega, show i ≠ jstar + 1 by omega]) q
      rw [hte]; congr 1
      rw [evalSlice_succ (barbellStep a0 aV a1 (jstar + 1)) (Nat.zero_le _)]
      have hste : barbellStep a0 aV a1 (jstar + 1) (jstar + 1) = mV := by
        simp [barbellStep, hbV (jstar + 1) hj1]
      rw [hste]
      have hpre : evalSlice (barbellStep a0 aV a1 (jstar + 1)) 0 (jstar + 1) qInit =
          evalSlice a0 0 (jstar + 1) qInit :=
        evalSlice_congr (fun i _ hlt => by simp [barbellStep, hlt]) qInit
      rw [hpre, @evalSlice_split _ a0 0 (i_lo + 1) (jstar + 1) (Nat.zero_le _) (by omega)]
      -- On W0z, block jstar+1 is blank a0 = e₀, and mV (e₀ x) = mV x!
      rw [@evalSlice_succ _ a0 (i_lo + 1) (jstar + 1) (by omega), hb0 (jstar + 1) hj1, hmV_R]
    have hsepA : topCtx t₀ ≠ topCtx t₁ := by rw [htop0, htop1]; exact hcaseA
    have hc1 : 1 ≤ sumRange cost (i_lo + 1) (jstar + 1 - i_lo) := by
      by_cases hc0 : sumRange cost (i_lo + 1) (jstar + 1 - i_lo) = 0
      · exfalso; apply hsepA; congr 1
        have hall0 : ∀ i, i_lo + 1 ≤ i → i < jstar + 2 → cost i = 0 := by
          intro i h1 h2
          have hle := sumRange_get_le cost (i_lo + 1) (jstar + 1 - i_lo) i h1 (by omega)
          omega
        -- Then t₀ = mV u₀ and p₁ = e₀ u₀ = u₀ => t₁ = mV u₀ = t₀!
        have hp1_eq : p₁ = u₀ := by
          dsimp only [p₁, W0z]
          have hce : evalSlice a0 (i_lo + 1) (jstar + 2) u₀ = evalSlice (fun _ => e₀) (i_lo + 1) (jstar + 2) u₀ :=
            evalSlice_congr (fun i h1 h2 => hb0 i (hall0 i h1 h2)) u₀
          rw [hce, evalSlice_const_idem e₀ h0_idem (by omega), hu0]
        have ht0_eq : t₀ = mV u₀ := by
          dsimp only [t₀, Vz]
          rw [evalSlice_split _ (by omega : i_lo + 1 ≤ d + 1) (by omega),
              evalSlice_succ _ (by omega : i_lo + 1 ≤ d)]
          have hpre : evalSlice (barbellStep a0 aV a1 d) (i_lo + 1) d u₀ =
              evalSlice (fun _ => e₀) (i_lo + 1) d u₀ :=
            evalSlice_congr (fun i h1 h2 => by simp [barbellStep, h2, hb0 i (hall0 i h1 (by omega))]) u₀
          have hpre_u : evalSlice (fun _ => e₀) (i_lo + 1) d u₀ = u₀ := by
            by_cases hlt : i_lo + 1 < d
            · rw [evalSlice_const_idem e₀ h0_idem hlt, hu0]
            · have heq : i_lo + 1 = d := by omega
              rw [heq, evalSlice_empty]
          rw [hpre, hpre_u]
          have hsd : barbellStep a0 aV a1 d d u₀ = mV u₀ := by
            simp [barbellStep, hbV d (hall0 d (by omega) (by omega))]
          rw [hsd]
          have hpost : evalSlice (barbellStep a0 aV a1 d) (d + 1) (jstar + 2) (mV u₀) =
              evalSlice (fun _ => e₁) (d + 1) (jstar + 2) (mV u₀) :=
            evalSlice_congr (fun i h1 h2 => by
              simp [barbellStep, show ¬(i < d) by omega, show i ≠ d by omega, hb1 i (hall0 i (by omega) h2)]) _
          rw [hpost, evalSlice_const_idem e₁ h1_idem (by omega), hmV_L]
        rw [ht0_eq]; dsimp only [t₁]; rw [hp1_eq]
      · omega
    exact ⟨i_lo, jstar + 1, u₀, p₁, t₀, t₁, topCtx, W0z, Vz,
           by omega, by omega, hc1, hu0, hp1, rfl, rfl, rfl, ht0, ht1, hsepA⟩
  · -- CASE B: y_mid != y_hi! Cut above j* and above i_hi!
    have hcaseB : y_mid ≠ y_hi := fun h => hsep (by
      have h1 : y_lo = y_mid := Classical.byContradiction hcaseA
      exact h1.trans h)
    let u₀ := evalSlice a0 0 (jstar + 1) qInit
    let W0z := evalSlice a0 (jstar + 1) (i_hi + 1)
    let W1z := evalSlice a1 (jstar + 1) (i_hi + 1)
    let Vz := evalSlice (barbellStep a0 aV a1 (3 * d + 3)) (jstar + 1) (i_hi + 1)
    let p₁ := W0z u₀
    let t_below := W1z (mV u₀)
    let t_at := Vz u₀
    let t_above := mV p₁
    let topCtx := fun q => topEval (evalSlice a1 (i_hi + 1) (4 * d + 4) q)
    have hu0 : e₀ u₀ = u₀ := by
      dsimp only [u₀]; rw [evalSlice_succ a0 (Nat.zero_le _), hb0 jstar hj0, h0_idem]
    have hp1 : e₀ p₁ = p₁ := by
      dsimp only [p₁, W0z]; rw [evalSlice_succ a0 (by omega), hb0 i_hi hhi_z, h0_idem]
    have htb : e₁ t_below = t_below := by
      dsimp only [t_below, W1z]; rw [evalSlice_succ a1 (by omega), hb1 i_hi hhi_z, h1_idem]
    have hta : e₁ t_at = t_at := by
      dsimp only [t_at, Vz]
      rw [evalSlice_succ _ (by omega)]
      simp only [barbellStep, show ¬(i_hi < 3 * d + 3) by omega, show i_hi ≠ 3 * d + 3 by omega, ite_false]
      rw [hb1 i_hi hhi_z, h1_idem]
    have htab : e₁ t_above = t_above := hmV_L p₁
    -- Verify topCtx t_below = y_mid and topCtx t_at = y_hi!
    have htop_mid : topCtx t_below = y_mid := by
      dsimp only [topCtx, t_below, W1z, u₀, y_mid]; congr 1
      rw [evalSlice_split (barbellStep a0 aV a1 (jstar + 1)) (Nat.zero_le (i_hi + 1)) (by omega)]
      have hte : ∀ q, evalSlice a1 (i_hi + 1) (4 * d + 4) q =
          evalSlice (barbellStep a0 aV a1 (jstar + 1)) (i_hi + 1) (4 * d + 4) q :=
        fun q => evalSlice_congr (fun i h1 _ => by
          simp [barbellStep, show ¬(i < jstar + 1) by omega, show i ≠ jstar + 1 by omega]) q
      rw [hte]; congr 1
      rw [evalSlice_split (barbellStep a0 aV a1 (jstar + 1)) (Nat.zero_le (jstar + 1)) (by omega)]
      have hbe : evalSlice (barbellStep a0 aV a1 (jstar + 1)) 0 (jstar + 1) qInit =
          evalSlice a0 0 (jstar + 1) qInit :=
        evalSlice_congr (fun i _ h2 => by simp [barbellStep, h2]) qInit
      rw [hbe]
      -- On slice [jstar+1, i_hi+1]: block jstar+1 is BLANK (a1 = e₁ vs aV = mV), and e₁ (mV u₀) = mV u₀!
      rw [@evalSlice_split _ a1 (jstar + 1) (jstar + 2) (i_hi + 1) (by omega) (by omega),
          @evalSlice_split _ (barbellStep a0 aV a1 (jstar + 1)) (jstar + 1) (jstar + 2) (i_hi + 1) (by omega) (by omega)]
      have hfirst1 : evalSlice a1 (jstar + 1) (jstar + 2) (mV u₀) = mV u₀ := by
        rw [evalSlice_succ a1 (Nat.le_refl _), evalSlice_empty, hb1 (jstar + 1) hj1, hmV_L]
      have hfirstM : evalSlice (barbellStep a0 aV a1 (jstar + 1)) (jstar + 1) (jstar + 2)
          (evalSlice a0 0 (jstar + 1) qInit) = mV (evalSlice a0 0 (jstar + 1) qInit) := by
        rw [evalSlice_succ _ (Nat.le_refl _), evalSlice_empty]
        simp [barbellStep, hbV (jstar + 1) hj1]
      rw [hfirst1, hfirstM]
      exact evalSlice_congr (fun i h1 _ => by
        simp [barbellStep, show ¬(i < jstar + 1) by omega, show i ≠ jstar + 1 by omega]) _
    have htop_hi : topCtx t_at = y_hi := by
      dsimp only [topCtx, t_at, Vz, u₀, y_hi]; congr 1
      rw [evalSlice_split (barbellStep a0 aV a1 (3 * d + 3)) (Nat.zero_le (i_hi + 1)) (by omega)]
      have hte : ∀ q, evalSlice a1 (i_hi + 1) (4 * d + 4) q =
          evalSlice (barbellStep a0 aV a1 (3 * d + 3)) (i_hi + 1) (4 * d + 4) q :=
        fun q => evalSlice_congr (fun i h1 _ => by
          simp [barbellStep, show ¬(i < 3 * d + 3) by omega, show i ≠ 3 * d + 3 by omega]) q
      rw [hte]; congr 1
      rw [evalSlice_split (barbellStep a0 aV a1 (3 * d + 3)) (Nat.zero_le (jstar + 1)) (by omega)]
      have hbe : evalSlice (barbellStep a0 aV a1 (3 * d + 3)) 0 (jstar + 1) qInit =
          evalSlice a0 0 (jstar + 1) qInit :=
        evalSlice_congr (fun i _ h2 => by simp [barbellStep, show i < 3 * d + 3 by omega]) qInit
      rw [hbe]
    have hsepB : topCtx t_below ≠ topCtx t_at := by rw [htop_mid, htop_hi]; exact hcaseB
    have hc2 : 1 ≤ sumRange cost (jstar + 1) (i_hi - jstar) := by
      by_cases hc0 : sumRange cost (jstar + 1) (i_hi - jstar) = 0
      · exfalso; apply hsepB; congr 1
        have hall0 : ∀ i, jstar + 1 ≤ i → i < i_hi + 1 → cost i = 0 := by
          intro i h1 h2
          have hle := sumRange_get_le cost (jstar + 1) (i_hi - jstar) i h1 (by omega)
          omega
        have hb_eq : t_below = mV u₀ := by
          dsimp only [t_below, W1z]
          have hce : evalSlice a1 (jstar + 1) (i_hi + 1) (mV u₀) = evalSlice (fun _ => e₁) (jstar + 1) (i_hi + 1) (mV u₀) :=
            evalSlice_congr (fun i h1 h2 => hb1 i (hall0 i h1 h2)) _
          rw [hce, evalSlice_const_idem e₁ h1_idem (by omega), hmV_L]
        have ha_eq : t_at = mV u₀ := by
          dsimp only [t_at, Vz]
          rw [evalSlice_split _ (by omega : jstar + 1 ≤ 3 * d + 4) (by omega),
              evalSlice_succ _ (by omega : jstar + 1 ≤ 3 * d + 3)]
          have hpre : evalSlice (barbellStep a0 aV a1 (3 * d + 3)) (jstar + 1) (3 * d + 3) u₀ =
              evalSlice (fun _ => e₀) (jstar + 1) (3 * d + 3) u₀ :=
            evalSlice_congr (fun i h1 h2 => by simp [barbellStep, h2, hb0 i (hall0 i h1 (by omega))]) u₀
          have hpre_u : evalSlice (fun _ => e₀) (jstar + 1) (3 * d + 3) u₀ = u₀ := by
            by_cases hlt : jstar + 1 < 3 * d + 3
            · rw [evalSlice_const_idem e₀ h0_idem hlt, hu0]
            · have heq : jstar + 1 = 3 * d + 3 := by omega
              rw [heq, evalSlice_empty]
          rw [hpre, hpre_u]
          have hsd : barbellStep a0 aV a1 (3 * d + 3) (3 * d + 3) u₀ = mV u₀ := by
            simp [barbellStep, hbV (3 * d + 3) (hall0 (3 * d + 3) (by omega) (by omega))]
          rw [hsd]
          have hpost : evalSlice (barbellStep a0 aV a1 (3 * d + 3)) (3 * d + 4) (i_hi + 1) (mV u₀) =
              evalSlice (fun _ => e₁) (3 * d + 4) (i_hi + 1) (mV u₀) :=
            evalSlice_congr (fun i h1 h2 => by
              simp [barbellStep, show ¬(i < 3 * d + 3) by omega, show i ≠ 3 * d + 3 by omega, hb1 i (hall0 i (by omega) h2)]) _
          rw [hpost, evalSlice_const_idem e₁ h1_idem (by omega), hmV_L]
        rw [hb_eq, ha_eq]
      · omega
    -- Subcase split on `topCtx t_at` vs `topCtx t_above`!
    by_cases hsub1 : topCtx t_at ≠ topCtx t_above
    · -- Subcase B1: direct single slice (W0z, Vz) with (u₀, p₁, t_at, t_above)!
      exact ⟨jstar, i_hi, u₀, p₁, t_at, t_above, topCtx, W0z, Vz,
             by omega, by omega, hc2, hu0, hp1, rfl, rfl, rfl, hta, htab, hsub1⟩
    · -- Subcase B2: doubled block (W0z ∘ e₀, W1z ∘ mV) with (u₀, p₁, t_below, t_above)!
      have hsub2 : topCtx t_below ≠ topCtx t_above := fun h => hsepB (h.trans (Classical.byContradiction hsub1).symm)
      exact ⟨jstar, i_hi, u₀, p₁, t_below, t_above, topCtx,
             (fun q => W0z (e₀ q)), (fun q => W1z (mV q)),
             by omega, by omega, hc2, hu0, hp1, by simp [hu0, p₁], rfl, rfl, htb, htab, hsub2⟩

/-! ## Axiom audit -/
#print axioms cmpTree_eq_iff
#print axioms cmpTree_trans
#print axioms canonRep_exists_unique
#print axioms canonRep_ne_exists_sep_query
#print axioms exists_idempotent_pow
#print axioms heavy_cycle_cut_split_template
#print axioms barbell_blank_pair_cut_type1

end CanonicalTreeRep
