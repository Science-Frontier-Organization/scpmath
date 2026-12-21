import Std
/- No mathlib. Standalone formalization for R9 Phase 4:
   1. Generic total single-valued magma generation trees, HS, and Phase 2
      liftShape (+1) + left-spine repetition (+2) HS bounds.
   2. Part A (AC^c-hardness core): Unbounded fan-in AND/OR circuits encoded
      into a conflict-free total single-valued magma using left-comb wire chains.
      Soundness, completeness with HS <= andDepth(g) + 1 (independent of fan-in),
      and exact equivalence InGen <-> eval = true.
   3. Part B (NL-Depth(O(log n))-hardness core): Layered guarded-graph (STCON)
      circuits encoded into a conflict-free total single-valued magma.
      Soundness, completeness with HS <= layer + 1 (independent of path length
      and graph size), and exact equivalence InGen <-> ActiveReach.
   4. Part C (NC^2-hardness core): Explicit memoryless finite DFS reachability
      graph of a depth-H fan-in-2 Boolean subcircuit (with NOT/AND/OR/CONST/INP)
      above boundary values, proving exact sound-and-complete equivalence
      CDfsReach (eval [] []) (ret [] [] b) <-> evalSlice C vals H root = b
      and unique output value (mutually exclusive and exhaustive). -/
namespace LayeredMagma
set_option maxHeartbeats 2000000

/-! ## Common HS & magma generation infrastructure -/

def hsStep (a b : Nat) : Nat :=
  if a = b then a + 1 else max a b

theorem hsStep_ge_left (a b : Nat) : a ≤ hsStep a b := by
  unfold hsStep; split <;> omega

theorem hsStep_ge_right (a b : Nat) : b ≤ hsStep a b := by
  unfold hsStep; split <;> omega

theorem hsStep_le_max_succ (a b : Nat) : hsStep a b ≤ max a (b + 1) := by
  unfold hsStep; split <;> omega

theorem hsStep_le_of_le_of_lt {a b k : Nat} (ha : a ≤ k) (hb : b < k) :
    hsStep a b ≤ k := by
  unfold hsStep; split <;> omega

theorem hsStep_le_of_lt_of_le {a b k : Nat} (ha : a < k) (hb : b ≤ k) :
    hsStep a b ≤ k := by
  unfold hsStep; split <;> omega

theorem hsStep_le_iff (a b k : Nat) :
    hsStep a b ≤ k ↔ 1 ≤ k ∧ a ≤ k ∧ b ≤ k ∧ (a < k ∨ b < k) := by
  unfold hsStep; split <;> omega

inductive GenTree (α : Type) where
  | leaf (a : α) : GenTree α
  | node (l r : GenTree α) : GenTree α

def GenTree.hs {α : Type} : GenTree α → Nat
  | .leaf _ => 0
  | .node l r => hsStep l.hs r.hs

def evalGen {α : Type} (op : α → α → α) : GenTree α → α
  | .leaf a => a
  | .node l r => op (evalGen op l) (evalGen op r)

def ValidGen {α : Type} (base : α → Prop) : GenTree α → Prop
  | .leaf a => base a
  | .node l r => ValidGen base l ∧ ValidGen base r

def InGen {α : Type} (op : α → α → α) (base : α → Prop) (x : α) : Prop :=
  ∃ t : GenTree α, ValidGen base t ∧ evalGen op t = x

/-! ## Phase 2 R9 HS shift (liftShape adds +1, left-spine adds +1 more) -/

inductive Shape where
  | leaf : Shape
  | node : Shape → Shape → Shape
  deriving DecidableEq

def Shape.hs : Shape → Nat
  | .leaf => 0
  | .node l r => hsStep l.hs r.hs

def liftShape : Shape → Shape
  | .leaf => .node .leaf (.node .leaf .leaf)
  | .node l r => .node (liftShape l) (liftShape r)

theorem liftShape_hs (s : Shape) : (liftShape s).hs = s.hs + 1 := by
  induction s with
  | leaf => decide
  | node l r ihl ihr =>
    by_cases h : l.hs = r.hs <;> simp [liftShape, Shape.hs, ihl, ihr, hsStep, h] <;> omega

def repeatLeftShape (side : Shape) : Nat → Shape → Shape
  | 0, acc => acc
  | m + 1, acc => repeatLeftShape side m (.node acc side)

theorem repeatLeftShape_hs_le (side : Shape) (m : Nat) (acc : Shape) :
    (repeatLeftShape side m acc).hs ≤ max acc.hs (side.hs + 1) := by
  induction m generalizing acc with
  | zero => exact Nat.le_max_left _ _
  | succ m ih =>
    simp only [repeatLeftShape]
    have hstep := hsStep_le_max_succ acc.hs side.hs
    have hrec := ih (.node acc side)
    simp only [Shape.hs] at hrec
    omega

theorem r9_spine_hs_bound {side : Shape} {d : Nat} (hside : side.hs ≤ d + 1) (m : Nat) :
    (repeatLeftShape (liftShape side) m (.node .leaf (.node .leaf .leaf))).hs ≤ d + 3 := by
  have h1 := repeatLeftShape_hs_le (liftShape side) m (.node .leaf (.node .leaf .leaf))
  have h2 := liftShape_hs side
  have h3 : (Shape.node .leaf (.node .leaf .leaf)).hs = 1 := by decide
  omega

/-! ## Common list helper lemmas -/

private theorem getElem?_some_lt {α : Type} {l : List α} {i : Nat} {a : α}
    (h : l[i]? = some a) : i < l.length := by
  induction l generalizing i with
  | nil => simp at h
  | cons _ tl ih =>
    cases i with
    | zero => simp
    | succ i' =>
      simp only [List.getElem?_cons_succ] at h
      simp only [List.length_cons]
      have := ih h; omega

private theorem mem_of_getElem?_some {α : Type} {l : List α} {i : Nat} {a : α}
    (h : l[i]? = some a) : a ∈ l := by
  induction l generalizing i with
  | nil => simp at h
  | cons hd tl ih =>
    cases i with
    | zero => simp at h; subst h; simp
    | succ i' =>
      simp only [List.getElem?_cons_succ] at h
      exact List.mem_cons_of_mem hd (ih h)

private theorem mem_exists_idx {α : Type} {l : List α} {a : α} (h : a ∈ l) :
    ∃ idx : Nat, l[idx]? = some a := by
  induction l with
  | nil => cases h
  | cons hd tl ih =>
    simp only [List.mem_cons] at h
    rcases h with rfl | ht
    · exact ⟨0, rfl⟩
    · rcases ih ht with ⟨idx, hi⟩; exact ⟨idx + 1, hi⟩

private theorem all_eq_true_iff {α : Type} (l : List α) (f : α → Bool) :
    l.all f = true ↔ ∀ a ∈ l, f a = true := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.all_cons, Bool.and_eq_true, ih, List.mem_cons]
    constructor
    · rintro ⟨hh, ht⟩ a (rfl | ha)
      · exact hh
      · exact ht a ha
    · intro h
      exact ⟨h hd (Or.inl rfl), fun a ha => h a (Or.inr ha)⟩

private theorem any_eq_true_iff {α : Type} (l : List α) (f : α → Bool) :
    l.any f = true ↔ ∃ a ∈ l, f a = true := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.any_cons, Bool.or_eq_true, ih, List.mem_cons]
    constructor
    · rintro (hh | ⟨a, ha, hfa⟩)
      · exact ⟨hd, Or.inl rfl, hh⟩
      · exact ⟨a, Or.inr ha, hfa⟩
    · rintro ⟨a, rfl | ha, hfa⟩
      · exact Or.inl hfa
      · exact Or.inr ⟨a, ha, hfa⟩

private theorem all_congr_mem {α : Type} (l : List α) (f₁ f₂ : α → Bool)
    (h : ∀ a ∈ l, f₁ a = f₂ a) : l.all f₁ = l.all f₂ := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.all_cons]
    rw [h a (by simp), ih (fun b hb => h b (by simp [hb]))]

private theorem any_congr_mem {α : Type} (l : List α) (f₁ f₂ : α → Bool)
    (h : ∀ a ∈ l, f₁ a = f₂ a) : l.any f₁ = l.any f₂ := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.any_cons]
    rw [h a (by simp), ih (fun b hb => h b (by simp [hb]))]

/-! ## Part A: Unbounded-fan-in AC circuits into single-valued GEN magma -/

inductive AcGate (n : Nat) where
  | const0 : AcGate n
  | const1 : AcGate n
  | posIn (i : Fin n) : AcGate n
  | negIn (i : Fin n) : AcGate n
  | andG (us : List Nat) : AcGate n
  | orG (us : List Nat) : AcGate n
  deriving DecidableEq

structure AcCirc (n : Nat) where
  gates : List (AcGate n)

def AcAcyclic {n : Nat} (C : AcCirc n) : Prop :=
  ∀ g, g < C.gates.length →
    match C.gates[g]? with
    | some (.andG us) => ∀ u ∈ us, u < g
    | some (.orG us) => ∀ u ∈ us, u < g
    | _ => True

def acEvalAux {n : Nat} (C : AcCirc n) (x : Fin n → Bool) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, g =>
    match C.gates[g]? with
    | some .const0 => false
    | some .const1 => true
    | some (.posIn i) => x i
    | some (.negIn i) => !(x i)
    | some (.andG us) => us.all (fun u => acEvalAux C x fuel u)
    | some (.orG us) => us.any (fun u => acEvalAux C x fuel u)
    | none => false

def acEval {n : Nat} (C : AcCirc n) (x : Fin n → Bool) (g : Nat) : Bool :=
  acEvalAux C x (g + 1) g

theorem acEvalAux_irrel {n : Nat} (C : AcCirc n) (x : Fin n → Bool) (hacyc : AcAcyclic C) :
    ∀ f₁ f₂ g, g < C.gates.length → g < f₁ → g < f₂ →
      acEvalAux C x f₁ g = acEvalAux C x f₂ g := by
  intro f₁
  induction f₁ with
  | zero => intro _ _ _ hf1; omega
  | succ f₁ ih =>
    intro f₂ g hg hf1 hf2
    cases f₂ with
    | zero => omega
    | succ f₂ =>
      have ha := hacyc g hg
      simp only [acEvalAux]
      cases hget : C.gates[g]? with
      | none => rfl
      | some gate =>
        rw [hget] at ha
        cases gate with
        | const0 => rfl
        | const1 => rfl
        | posIn _ => rfl
        | negIn _ => rfl
        | andG us =>
          dsimp only at ha
          exact all_congr_mem us _ _ (fun u hu => ih f₂ u (by have := ha u hu; omega)
            (by have := ha u hu; omega) (by have := ha u hu; omega))
        | orG us =>
          dsimp only at ha
          exact any_congr_mem us _ _ (fun u hu => ih f₂ u (by have := ha u hu; omega)
            (by have := ha u hu; omega) (by have := ha u hu; omega))

theorem acEval_and_eq {n : Nat} {C : AcCirc n} {x : Fin n → Bool} (hacyc : AcAcyclic C)
    {g : Nat} {us : List Nat} (hget : C.gates[g]? = some (.andG us)) :
    acEval C x g = true ↔ ∀ u ∈ us, acEval C x u = true := by
  have hg := getElem?_some_lt hget
  have ha := hacyc g hg; rw [hget] at ha; dsimp only at ha
  have hstep : acEval C x g = us.all (fun u => acEvalAux C x g u) := by
    unfold acEval; simp only [acEvalAux, hget]
  rw [hstep, all_eq_true_iff]
  constructor
  · intro h u hu
    have hirr := acEvalAux_irrel C x hacyc g (u + 1) u (by have := ha u hu; omega) (ha u hu) (by omega)
    unfold acEval; rw [← hirr]; exact h u hu
  · intro h u hu
    have hirr := acEvalAux_irrel C x hacyc g (u + 1) u (by have := ha u hu; omega) (ha u hu) (by omega)
    rw [hirr]; exact h u hu

theorem acEval_or_eq {n : Nat} {C : AcCirc n} {x : Fin n → Bool} (hacyc : AcAcyclic C)
    {g : Nat} {us : List Nat} (hget : C.gates[g]? = some (.orG us)) :
    acEval C x g = true ↔ ∃ u ∈ us, acEval C x u = true := by
  have hg := getElem?_some_lt hget
  have ha := hacyc g hg; rw [hget] at ha; dsimp only at ha
  have hstep : acEval C x g = us.any (fun u => acEvalAux C x g u) := by
    unfold acEval; simp only [acEvalAux, hget]
  rw [hstep, any_eq_true_iff]
  constructor
  · rintro ⟨u, hu, hval⟩
    have hirr := acEvalAux_irrel C x hacyc g (u + 1) u (by have := ha u hu; omega) (ha u hu) (by omega)
    exact ⟨u, hu, by unfold acEval; rw [← hirr]; exact hval⟩
  · rintro ⟨u, hu, hval⟩
    have hirr := acEvalAux_irrel C x hacyc g (u + 1) u (by have := ha u hu; omega) (ha u hu) (by omega)
    exact ⟨u, hu, by rw [hirr]; exact hval⟩

def listMax : List Nat → Nat
  | [] => 0
  | a :: t => max a (listMax t)

theorem le_listMax_of_mem {a : Nat} {l : List Nat} (h : a ∈ l) : a ≤ listMax l := by
  induction l with
  | nil => cases h
  | cons hd tl ih =>
    simp only [List.mem_cons] at h
    simp only [listMax]
    rcases h with rfl | ht
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih ht) (Nat.le_max_right _ _)

def acAndDepthAux {n : Nat} (C : AcCirc n) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, g =>
    match C.gates[g]? with
    | some (.andG us) =>
      match us with
      | [] => 0
      | _ => 1 + listMax (us.map (fun u => acAndDepthAux C fuel u))
    | some (.orG us) => listMax (us.map (fun u => acAndDepthAux C fuel u))
    | _ => 0

def acAndDepth {n : Nat} (C : AcCirc n) (g : Nat) : Nat :=
  acAndDepthAux C (g + 1) g

theorem acAndDepthAux_irrel {n : Nat} (C : AcCirc n) (hacyc : AcAcyclic C) :
    ∀ f₁ f₂ g, g < C.gates.length → g < f₁ → g < f₂ →
      acAndDepthAux C f₁ g = acAndDepthAux C f₂ g := by
  have map_congr : ∀ (l : List Nat) (f₁ f₂ : Nat → Nat),
      (∀ u ∈ l, f₁ u = f₂ u) → l.map f₁ = l.map f₂ := by
    intro l f₁ f₂ h
    induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [List.map_cons]
      rw [h a (by simp), ih (fun b hb => h b (by simp [hb]))]
  intro f₁
  induction f₁ with
  | zero => intro _ _ _ hf1; omega
  | succ f₁ ih =>
    intro f₂ g hg hf1 hf2
    cases f₂ with
    | zero => omega
    | succ f₂ =>
      have ha := hacyc g hg
      simp only [acAndDepthAux]
      cases hget : C.gates[g]? with
      | none => rfl
      | some gate =>
        rw [hget] at ha
        cases gate with
        | const0 => rfl
        | const1 => rfl
        | posIn _ => rfl
        | negIn _ => rfl
        | andG us =>
          dsimp only at ha
          cases us with
          | nil => rfl
          | cons u₀ ut =>
            have hm := map_congr (u₀ :: ut) (acAndDepthAux C f₁) (acAndDepthAux C f₂)
              (fun u hu => ih f₂ u (by have := ha u hu; omega)
                (by have := ha u hu; omega) (by have := ha u hu; omega))
            simp only [hm]
        | orG us =>
          dsimp only at ha
          have hm := map_congr us (acAndDepthAux C f₁) (acAndDepthAux C f₂)
            (fun u hu => ih f₂ u (by have := ha u hu; omega)
              (by have := ha u hu; omega) (by have := ha u hu; omega))
          simp only [hm]

theorem acAndDepth_le_of_and {n : Nat} {C : AcCirc n} (hacyc : AcAcyclic C)
    {g : Nat} {us : List Nat} (hget : C.gates[g]? = some (.andG us)) {u : Nat} (hu : u ∈ us) :
    acAndDepth C u + 1 ≤ acAndDepth C g := by
  have hg := getElem?_some_lt hget
  have ha := hacyc g hg; rw [hget] at ha; dsimp only at ha
  have hu_lt := ha u hu
  have hirr := acAndDepthAux_irrel C hacyc g (u + 1) u (by omega) hu_lt (by omega)
  cases us with
  | nil => cases hu
  | cons u₀ ut =>
    have hmem : acAndDepthAux C g u ∈ (u₀ :: ut).map (fun v => acAndDepthAux C g v) :=
      List.mem_map.mpr ⟨u, hu, rfl⟩
    have hle := le_listMax_of_mem hmem
    have hstep : acAndDepth C g = 1 + listMax ((u₀ :: ut).map (fun v => acAndDepthAux C g v)) := by
      unfold acAndDepth; simp only [acAndDepthAux, hget]
    rw [hstep]; unfold acAndDepth; rw [← hirr]; omega

theorem acAndDepth_le_of_or {n : Nat} {C : AcCirc n} (hacyc : AcAcyclic C)
    {g : Nat} {us : List Nat} (hget : C.gates[g]? = some (.orG us)) {u : Nat} (hu : u ∈ us) :
    acAndDepth C u ≤ acAndDepth C g := by
  have hg := getElem?_some_lt hget
  have ha := hacyc g hg; rw [hget] at ha; dsimp only at ha
  have hu_lt := ha u hu
  have hirr := acAndDepthAux_irrel C hacyc g (u + 1) u (by omega) hu_lt (by omega)
  have hmem : acAndDepthAux C g u ∈ us.map (fun v => acAndDepthAux C g v) :=
    List.mem_map.mpr ⟨u, hu, rfl⟩
  have hle := le_listMax_of_mem hmem
  have hstep : acAndDepth C g = listMax (us.map (fun v => acAndDepthAux C g v)) := by
    unfold acAndDepth; simp only [acAndDepthAux, hget]
  rw [hstep]; unfold acAndDepth; rw [← hirr]; exact hle

inductive AcElem where
  | bot : AcElem
  | gate (g : Nat) : AcElem
  | sel (g : Nat) : AcElem
  | wire (g i : Nat) : AcElem
  deriving DecidableEq

def acBase {n : Nat} (C : AcCirc n) (x : Fin n → Bool) : AcElem → Prop
  | .gate g =>
    match C.gates[g]? with
    | some .const1 => True
    | some (.posIn i) => x i = true
    | some (.negIn i) => x i = false
    | some (.andG []) => True
    | _ => False
  | .sel g =>
    match C.gates[g]? with
    | some (.orG _) => True
    | _ => False
  | .wire g 0 =>
    match C.gates[g]? with
    | some (.andG (_ :: _)) => True
    | _ => False
  | _ => False

def acOp {n : Nat} (C : AcCirc n) : AcElem → AcElem → AcElem
  | .sel g, .gate u =>
    match C.gates[g]? with
    | some (.orG us) => if u ∈ us then .gate g else .bot
    | _ => .bot
  | .wire g i, .gate u =>
    match C.gates[g]? with
    | some (.andG us) =>
      if us[i]? = some u then
        if i + 1 = us.length then .gate g else .wire g (i + 1)
      else .bot
    | _ => .bot
  | _, _ => .bot

def acInv {n : Nat} (C : AcCirc n) (x : Fin n → Bool) : AcElem → Prop
  | .bot => True
  | .gate g => acEval C x g = true
  | .sel g =>
    match C.gates[g]? with
    | some (.orG _) => True
    | _ => False
  | .wire g i =>
    match C.gates[g]? with
    | some (.andG us) => i < us.length ∧ ∀ j u, j < i → us[j]? = some u → acEval C x u = true
    | _ => False

theorem acInv_base {n : Nat} (C : AcCirc n) (x : Fin n → Bool) {e : AcElem}
    (hb : acBase C x e) : acInv C x e := by
  cases e with
  | bot => trivial
  | gate g =>
    cases hget : C.gates[g]? with
    | none => simp only [acBase, hget] at hb
    | some gate =>
      simp only [acBase, hget] at hb
      cases gate with
      | const0 => cases hb
      | const1 => simp [acInv, acEval, acEvalAux, hget]
      | posIn i => simp [acInv, acEval, acEvalAux, hget, hb]
      | negIn i => simp [acInv, acEval, acEvalAux, hget, hb]
      | andG us =>
        cases us with
        | nil => simp [acInv, acEval, acEvalAux, hget]
        | cons _ _ => cases hb
      | orG _ => cases hb
  | sel g => exact hb
  | wire g i =>
    cases i with
    | zero =>
      cases hget : C.gates[g]? with
      | none => simp only [acBase, hget] at hb
      | some gate =>
        simp only [acBase, hget] at hb
        cases gate with
        | andG us =>
          cases us with
          | nil => cases hb
          | cons _ _ => simp only [acInv, hget]; exact ⟨by simp, fun j _ hj _ => by omega⟩
        | const0 => cases hb
        | const1 => cases hb
        | posIn _ => cases hb
        | negIn _ => cases hb
        | orG _ => cases hb
    | succ _ => cases hb

theorem acInv_op {n : Nat} (C : AcCirc n) (x : Fin n → Bool) (hacyc : AcAcyclic C)
    {e₁ e₂ : AcElem} (h1 : acInv C x e₁) (h2 : acInv C x e₂) :
    acInv C x (acOp C e₁ e₂) := by
  cases e₁ with
  | bot => trivial
  | gate _ => trivial
  | sel g =>
    cases e₂ with
    | bot => trivial
    | sel _ => trivial
    | wire _ _ => trivial
    | gate u =>
      cases hget : C.gates[g]? with
      | none => simp [acOp, hget, acInv]
      | some gate =>
        cases gate with
        | orG us =>
          simp only [acOp, hget]
          by_cases hu : u ∈ us
          · simp only [hu, ↓reduceIte]
            exact (acEval_or_eq hacyc hget).mpr ⟨u, hu, h2⟩
          · simp only [hu, ↓reduceIte, acInv]
        | const0 => simp [acOp, hget, acInv]
        | const1 => simp [acOp, hget, acInv]
        | posIn _ => simp [acOp, hget, acInv]
        | negIn _ => simp [acOp, hget, acInv]
        | andG _ => simp [acOp, hget, acInv]
  | wire g i =>
    cases e₂ with
    | bot => trivial
    | sel _ => trivial
    | wire _ _ => trivial
    | gate u =>
      cases hget : C.gates[g]? with
      | none => simp [acOp, hget, acInv]
      | some gate =>
        cases gate with
        | andG us =>
          simp only [acOp, hget]
          by_cases hidx : us[i]? = some u
          · simp only [hidx, ↓reduceIte]
            simp only [acInv, hget] at h1
            by_cases hlast : i + 1 = us.length
            · simp only [hlast, ↓reduceIte, acInv]
              refine (acEval_and_eq hacyc hget).mpr ?_
              intro v hv
              rcases mem_exists_idx hv with ⟨j, hj⟩
              have hjlt := getElem?_some_lt hj
              by_cases hji : j < i
              · exact h1.2 j v hji hj
              · have hjeq : j = i := by omega
                subst hjeq
                rw [hidx] at hj; cases hj; exact h2
            · simp only [hlast, ↓reduceIte, acInv, hget]
              refine ⟨by omega, ?_⟩
              intro j v hj hv
              by_cases hji : j < i
              · exact h1.2 j v hji hv
              · have hjeq : j = i := by omega
                subst hjeq
                rw [hidx] at hv; cases hv; exact h2
          · simp only [hidx, ↓reduceIte, acInv]
        | const0 => simp [acOp, hget, acInv]
        | const1 => simp [acOp, hget, acInv]
        | posIn _ => simp [acOp, hget, acInv]
        | negIn _ => simp [acOp, hget, acInv]
        | orG _ => simp [acOp, hget, acInv]

theorem ac_soundness {n : Nat} (C : AcCirc n) (x : Fin n → Bool) (hacyc : AcAcyclic C)
    {g : Nat} (hin : InGen (acOp C) (acBase C x) (.gate g)) :
    acEval C x g = true := by
  have htree : ∀ t : GenTree AcElem, ValidGen (acBase C x) t → acInv C x (evalGen (acOp C) t) := by
    intro t
    induction t with
    | leaf a => intro hb; exact acInv_base C x hb
    | node l r ihl ihr =>
      rintro ⟨hl, hr⟩
      exact acInv_op C x hacyc (ihl hl) (ihr hr)
  rcases hin with ⟨t, hv, heq⟩
  have hi := htree t hv
  rw [heq] at hi
  exact hi

private theorem build_and_chain {n : Nat} (C : AcCirc n) (x : Fin n → Bool)
    (g : Nat) (us : List Nat) (hget : C.gates[g]? = some (.andG us))
    (D : Nat)
    (hsub : ∀ u ∈ us, ∃ t : GenTree AcElem, ValidGen (acBase C x) t ∧
      evalGen (acOp C) t = .gate u ∧ t.hs ≤ D) :
    ∀ (i : Nat) (acc : GenTree AcElem),
      ValidGen (acBase C x) acc →
      evalGen (acOp C) acc = .wire g i →
      acc.hs ≤ D + 1 →
      i < us.length →
      ∃ t : GenTree AcElem, ValidGen (acBase C x) t ∧
        evalGen (acOp C) t = .gate g ∧ t.hs ≤ D + 1 := by
  suffices aux : ∀ rem i (acc : GenTree AcElem),
      i + rem = us.length → 0 < rem →
      ValidGen (acBase C x) acc →
      evalGen (acOp C) acc = .wire g i →
      acc.hs ≤ D + 1 →
      ∃ t : GenTree AcElem, ValidGen (acBase C x) t ∧
        evalGen (acOp C) t = .gate g ∧ t.hs ≤ D + 1 by
    intro i acc hv he hhs hi
    exact aux (us.length - i) i acc (by omega) (by omega) hv he hhs
  intro rem
  induction rem with
  | zero => intro _ _ _ hpos; omega
  | succ rem ih =>
    intro i acc hsum _ hv he hhs
    have hlt : i < us.length := by omega
    have hidx : ∃ u : Nat, us[i]? = some u := by
      have aux_get : ∀ (l : List Nat) (j : Nat), j < l.length → ∃ u : Nat, l[j]? = some u := by
        intro l
        induction l with
        | nil => intro j hj; simp at hj
        | cons hd tl iht =>
          intro j hj
          cases j with
          | zero => exact ⟨hd, rfl⟩
          | succ j' => simp at hj; exact iht j' hj
      exact aux_get us i hlt
    rcases hidx with ⟨u, hu_idx⟩
    have hu_mem : u ∈ us := mem_of_getElem?_some hu_idx
    rcases hsub u hu_mem with ⟨tu, htu_v, htu_e, htu_hs⟩
    let next := GenTree.node acc tu
    have hnext_v : ValidGen (acBase C x) next := ⟨hv, htu_v⟩
    have hnext_hs : next.hs ≤ D + 1 := by
      simp only [next, GenTree.hs]
      have := hsStep_le_max_succ acc.hs tu.hs
      omega
    cases rem with
    | zero =>
      have hlast : i + 1 = us.length := by omega
      refine ⟨next, hnext_v, ?_, hnext_hs⟩
      simp only [next, evalGen, he, htu_e, acOp, hget, hu_idx, ↓reduceIte, hlast]
    | succ rem' =>
      have hnotlast : i + 1 ≠ us.length := by omega
      have hnext_e : evalGen (acOp C) next = .wire g (i + 1) := by
        simp only [next, evalGen, he, htu_e, acOp, hget, hu_idx, ↓reduceIte, hnotlast]
      exact ih (i + 1) next (by omega) (by omega) hnext_v hnext_e hnext_hs

theorem ac_completeness_hs_bound {n : Nat} (C : AcCirc n) (x : Fin n → Bool) (hacyc : AcAcyclic C) :
    ∀ g, acEval C x g = true →
      ∃ t : GenTree AcElem, ValidGen (acBase C x) t ∧
        evalGen (acOp C) t = .gate g ∧ t.hs ≤ acAndDepth C g + 1 := by
  have aux : ∀ bound g, g ≤ bound → acEval C x g = true →
      ∃ t : GenTree AcElem, ValidGen (acBase C x) t ∧
        evalGen (acOp C) t = .gate g ∧ t.hs ≤ acAndDepth C g + 1 := by
    intro bound
    induction bound with
    | zero =>
      intro g hgb hval
      have hg0 : g = 0 := by omega
      subst hg0
      cases hget : C.gates[0]? with
      | none => simp [acEval, acEvalAux, hget] at hval
      | some gate =>
        have hg := getElem?_some_lt hget
        have ha := hacyc 0 hg; simp only [hget] at ha
        cases gate with
        | const0 => simp [acEval, acEvalAux, hget] at hval
        | const1 => exact ⟨.leaf (.gate 0), by simp [ValidGen, acBase, hget], rfl, Nat.zero_le _⟩
        | posIn i =>
          simp [acEval, acEvalAux, hget] at hval
          exact ⟨.leaf (.gate 0), by simp [ValidGen, acBase, hget, hval], rfl, Nat.zero_le _⟩
        | negIn i =>
          simp [acEval, acEvalAux, hget] at hval
          exact ⟨.leaf (.gate 0), by simp [ValidGen, acBase, hget, hval], rfl, Nat.zero_le _⟩
        | andG us =>
          cases us with
          | nil => exact ⟨.leaf (.gate 0), by simp [ValidGen, acBase, hget], rfl, Nat.zero_le _⟩
          | cons u _ => have := ha u (by simp); omega
        | orG us =>
          simp only [acEval, acEvalAux, hget, any_eq_true_iff] at hval
          rcases hval with ⟨u, hu, _⟩
          have := ha u hu; omega
    | succ bound ih =>
      intro g hgb hval
      by_cases hle : g ≤ bound
      · exact ih g hle hval
      · have hgeq : g = bound + 1 := by omega
        cases hget : C.gates[g]? with
        | none => simp [acEval, acEvalAux, hget] at hval
        | some gate =>
          have hg := getElem?_some_lt hget
          have ha := hacyc g hg; simp only [hget] at ha
          cases gate with
          | const0 => simp [acEval, acEvalAux, hget] at hval
          | const1 => exact ⟨.leaf (.gate g), by simp [ValidGen, acBase, hget], rfl, Nat.zero_le _⟩
          | posIn i =>
            simp [acEval, acEvalAux, hget] at hval
            exact ⟨.leaf (.gate g), by simp [ValidGen, acBase, hget, hval], rfl, Nat.zero_le _⟩
          | negIn i =>
            simp [acEval, acEvalAux, hget] at hval
            exact ⟨.leaf (.gate g), by simp [ValidGen, acBase, hget, hval], rfl, Nat.zero_le _⟩
          | orG us =>
            rcases (acEval_or_eq hacyc hget).mp hval with ⟨u, hu, hu_val⟩
            have hu_lt := ha u hu
            rcases ih u (by omega) hu_val with ⟨tu, htu_v, htu_e, htu_hs⟩
            have hd := acAndDepth_le_of_or hacyc hget hu
            refine ⟨.node (.leaf (.sel g)) tu, ⟨by simp [ValidGen, acBase, hget], htu_v⟩, ?_, ?_⟩
            · simp [evalGen, htu_e, acOp, hget, hu]
            · simp only [GenTree.hs]
              exact hsStep_le_of_lt_of_le (a := 0) (b := tu.hs) (k := acAndDepth C g + 1)
                (by omega) (by omega)
          | andG us =>
            cases us with
            | nil =>
              exact ⟨.leaf (.gate g), by simp [ValidGen, acBase, hget], rfl, Nat.zero_le _⟩
            | cons u₀ ut =>
              have hall := (acEval_and_eq hacyc hget).mp hval
              have hsub : ∀ u ∈ (u₀ :: ut), ∃ t : GenTree AcElem, ValidGen (acBase C x) t ∧
                  evalGen (acOp C) t = .gate u ∧ t.hs ≤ acAndDepth C g := by
                intro u hu
                have hu_lt := ha u hu
                rcases ih u (by omega) (hall u hu) with ⟨tu, htu_v, htu_e, htu_hs⟩
                have hd := acAndDepth_le_of_and hacyc hget hu
                exact ⟨tu, htu_v, htu_e, by omega⟩
              exact build_and_chain C x g (u₀ :: ut) hget (acAndDepth C g) hsub
                0 (.leaf (.wire g 0)) (by simp [ValidGen, acBase, hget]) rfl (Nat.zero_le _) (by simp)
  intro g hval
  exact aux g g (Nat.le_refl _) hval

theorem ac_magma_equiv {n : Nat} (C : AcCirc n) (x : Fin n → Bool) (hacyc : AcAcyclic C) (g : Nat) :
    InGen (acOp C) (acBase C x) (.gate g) ↔ acEval C x g = true := by
  constructor
  · exact ac_soundness C x hacyc
  · intro h
    rcases ac_completeness_hs_bound C x hacyc g h with ⟨t, hv, he, _⟩
    exact ⟨t, hv, he⟩

/-! ## Part B: Layered guarded-graph (STCON-circuit) magma -/

inductive LayerEdge where
  | unguarded (u v : Nat) : LayerEdge
  | guarded (u v g' v' : Nat) : LayerEdge
  deriving DecidableEq

structure LayeredGraph where
  layers : Nat
  edges : Nat → Nat → List LayerEdge
  baseTrue : Nat → Bool

inductive ActiveReach (L : LayeredGraph) : Nat → Nat → Nat → Prop where
  | base (g : Nat) (h : L.baseTrue g = true) : ActiveReach L 0 g 0
  | start (j g : Nat) : ActiveReach L (j + 1) g 0
  | stepU {j g u v : Nat} (hreach : ActiveReach L (j + 1) g u)
      (he : LayerEdge.unguarded u v ∈ L.edges (j + 1) g) :
      ActiveReach L (j + 1) g v
  | stepG {j g u v g' v' : Nat} (hreach : ActiveReach L (j + 1) g u)
      (he : LayerEdge.guarded u v g' v' ∈ L.edges (j + 1) g)
      (hguard : ActiveReach L j g' v') :
      ActiveReach L (j + 1) g v

inductive LgElem where
  | bot : LgElem
  | node (j g u : Nat) : LgElem
  | unTag (j g idx : Nat) : LgElem
  | gTag (j g idx : Nat) : LgElem
  | wait (j g idx : Nat) : LgElem
  deriving DecidableEq

def lgBase (L : LayeredGraph) : LgElem → Prop
  | .node 0 g 0 => L.baseTrue g = true
  | .node (_ + 1) _ 0 => True
  | .unTag (j + 1) g idx =>
    match (L.edges (j + 1) g)[idx]? with
    | some (.unguarded _ _) => True
    | _ => False
  | .gTag (j + 1) g idx =>
    match (L.edges (j + 1) g)[idx]? with
    | some (.guarded _ _ _ _) => True
    | _ => False
  | _ => False

def lgOp (L : LayeredGraph) : LgElem → LgElem → LgElem
  | .node (j + 1) g u, .unTag (j' + 1) g' idx =>
    if j = j' ∧ g = g' then
      match (L.edges (j + 1) g)[idx]? with
      | some (.unguarded u' v) => if u = u' then .node (j + 1) g v else .bot
      | _ => .bot
    else .bot
  | .gTag (j + 1) g idx, .node j' g' v' =>
    if j = j' then
      match (L.edges (j + 1) g)[idx]? with
      | some (.guarded _ _ g'' v'') => if g' = g'' ∧ v' = v'' then .wait (j + 1) g idx else .bot
      | _ => .bot
    else .bot
  | .node (j + 1) g u, .wait (j' + 1) g' idx =>
    if j = j' ∧ g = g' then
      match (L.edges (j + 1) g)[idx]? with
      | some (.guarded u' v _ _) => if u = u' then .node (j + 1) g v else .bot
      | _ => .bot
    else .bot
  | _, _ => .bot

def lgInv (L : LayeredGraph) : LgElem → Prop
  | .bot => True
  | .node j g u => ActiveReach L j g u
  | .unTag (j + 1) g idx =>
    match (L.edges (j + 1) g)[idx]? with
    | some (.unguarded _ _) => True
    | _ => False
  | .unTag 0 _ _ => False
  | .gTag (j + 1) g idx =>
    match (L.edges (j + 1) g)[idx]? with
    | some (.guarded _ _ _ _) => True
    | _ => False
  | .gTag 0 _ _ => False
  | .wait (j + 1) g idx =>
    match (L.edges (j + 1) g)[idx]? with
    | some (.guarded _ _ g' v') => ActiveReach L j g' v'
    | _ => False
  | .wait 0 _ _ => False

theorem lg_soundness (L : LayeredGraph) {j g u : Nat}
    (hin : InGen (lgOp L) (lgBase L) (.node j g u)) :
    ActiveReach L j g u := by
  have hbase : ∀ e, lgBase L e → lgInv L e := by
    intro e hb
    cases e with
    | bot => trivial
    | node j g u =>
      cases j with
      | zero =>
        cases u with
        | zero => exact ActiveReach.base g hb
        | succ _ => cases hb
      | succ j =>
        cases u with
        | zero => exact ActiveReach.start j g
        | succ _ => cases hb
    | unTag j g idx => cases j <;> exact hb
    | gTag j g idx => cases j <;> exact hb
    | wait j g idx => cases hb
  have hop : ∀ e₁ e₂, lgInv L e₁ → lgInv L e₂ → lgInv L (lgOp L e₁ e₂) := by
    intro e₁ e₂ h1 h2
    cases e₁ with
    | bot => trivial
    | unTag _ _ _ => trivial
    | wait _ _ _ => trivial
    | node j g u =>
      cases j with
      | zero => trivial
      | succ j =>
        cases e₂ with
        | unTag j' g' idx =>
          cases j' with
          | zero => trivial
          | succ j' =>
            simp only [lgOp]
            split
            · rcases ‹j = j' ∧ g = g'› with ⟨rfl, rfl⟩
              cases hget : (L.edges (j + 1) g)[idx]? with
              | none => trivial
              | some edge =>
                cases edge with
                | unguarded u' v =>
                  dsimp only
                  split
                  · subst ‹u = u'›
                    exact ActiveReach.stepU h1 (mem_of_getElem?_some hget)
                  · trivial
                | guarded _ _ _ _ => trivial
            · trivial
        | wait j' g' idx =>
          cases j' with
          | zero => trivial
          | succ j' =>
            simp only [lgOp]
            split
            · rcases ‹j = j' ∧ g = g'› with ⟨rfl, rfl⟩
              cases hget : (L.edges (j + 1) g)[idx]? with
              | none => trivial
              | some edge =>
                cases edge with
                | unguarded _ _ => trivial
                | guarded u' v g'' v'' =>
                  dsimp only
                  split
                  · subst ‹u = u'›
                    simp only [lgInv, hget] at h2
                    exact ActiveReach.stepG h1 (mem_of_getElem?_some hget) h2
                  · trivial
            · trivial
        | _ => trivial
    | gTag j g idx =>
      cases j with
      | zero => trivial
      | succ j =>
        cases e₂ with
        | node j' g' v' =>
          simp only [lgOp]
          split
          · subst ‹j = j'›
            cases hget : (L.edges (j + 1) g)[idx]? with
            | none => trivial
            | some edge =>
              cases edge with
              | unguarded _ _ => trivial
              | guarded u' v g'' v'' =>
                dsimp only
                split
                · rcases ‹g' = g'' ∧ v' = v''› with ⟨rfl, rfl⟩
                  simp only [lgInv, hget]
                  exact h2
                · trivial
          · trivial
        | _ => trivial
  have htree : ∀ t : GenTree LgElem, ValidGen (lgBase L) t → lgInv L (evalGen (lgOp L) t) := by
    intro t
    induction t with
    | leaf a => exact hbase a
    | node l r ihl ihr => rintro ⟨hl, hr⟩; exact hop _ _ (ihl hl) (ihr hr)
  rcases hin with ⟨t, hv, heq⟩
  have hi := htree t hv
  rw [heq] at hi
  exact hi

theorem lg_completeness_hs_bound (L : LayeredGraph) {j g u : Nat}
    (hr : ActiveReach L j g u) :
    ∃ t : GenTree LgElem, ValidGen (lgBase L) t ∧
      evalGen (lgOp L) t = .node j g u ∧ t.hs ≤ j + 1 := by
  induction hr with
  | base g hb =>
    exact ⟨.leaf (.node 0 g 0), hb, rfl, by simp [GenTree.hs]⟩
  | start j g =>
    exact ⟨.leaf (.node (j + 1) g 0), trivial, rfl, by simp [GenTree.hs]⟩
  | @stepU j g u v _ he ih =>
    rcases ih with ⟨tu, htu_v, htu_e, htu_hs⟩
    rcases mem_exists_idx he with ⟨idx, hidx⟩
    let tag := GenTree.leaf (LgElem.unTag (j + 1) g idx)
    have htag_v : ValidGen (lgBase L) tag := by simp [tag, ValidGen, lgBase, hidx]
    refine ⟨.node tu tag, ⟨htu_v, htag_v⟩, ?_, ?_⟩
    · simp only [evalGen, htu_e, tag, lgOp, and_self, ↓reduceIte, hidx]
    · simp only [GenTree.hs, tag]
      exact hsStep_le_of_le_of_lt (a := tu.hs) (b := 0) (k := j + 2) htu_hs (by omega)
  | @stepG j g u v g' v' _ he _ ihu ihg =>
    rcases ihu with ⟨tu, htu_v, htu_e, htu_hs⟩
    rcases ihg with ⟨tg, htg_v, htg_e, htg_hs⟩
    rcases mem_exists_idx he with ⟨idx, hidx⟩
    let tag := GenTree.leaf (LgElem.gTag (j + 1) g idx)
    have htag_v : ValidGen (lgBase L) tag := by simp [tag, ValidGen, lgBase, hidx]
    let w := GenTree.node tag tg
    have hw_v : ValidGen (lgBase L) w := ⟨htag_v, htg_v⟩
    have hw_e : evalGen (lgOp L) w = .wait (j + 1) g idx := by
      simp only [w, evalGen, tag, htg_e, lgOp, ↓reduceIte, hidx, and_self]
    have hw_hs : w.hs ≤ j + 1 := by
      simp only [w, GenTree.hs, tag]
      exact hsStep_le_of_lt_of_le (a := 0) (b := tg.hs) (k := j + 1) (by omega) htg_hs
    refine ⟨.node tu w, ⟨htu_v, hw_v⟩, ?_, ?_⟩
    · simp only [evalGen, htu_e, hw_e, lgOp, and_self, ↓reduceIte, hidx]
    · simp only [GenTree.hs]
      have := hsStep_le_max_succ tu.hs w.hs
      omega

theorem lg_magma_equiv (L : LayeredGraph) (j g u : Nat) :
    InGen (lgOp L) (lgBase L) (.node j g u) ↔ ActiveReach L j g u := by
  constructor
  · exact lg_soundness L
  · intro hr
    rcases lg_completeness_hs_bound L hr with ⟨t, hv, he, _⟩
    exact ⟨t, hv, he⟩

/-! ## Part C: Depth-H fan-in-2 Boolean subcircuit memoryless DFS graph (NC^2 core) -/

inductive SGate where
  | const0 : SGate
  | const1 : SGate
  | inp (v : Nat) : SGate
  | notG (u : Nat) : SGate
  | andG (u v : Nat) : SGate
  | orG (u v : Nat) : SGate
  deriving DecidableEq

structure SliceCirc where
  gate : Nat → SGate

def evalSlice (C : SliceCirc) (vals : Nat → Bool) : Nat → Nat → Bool
  | 0, g => vals g
  | h + 1, g =>
    match C.gate g with
    | .const0 => false
    | .const1 => true
    | .inp v => vals v
    | .notG u => !(evalSlice C vals h u)
    | .andG u v => evalSlice C vals h u && evalSlice C vals h v
    | .orG u v => evalSlice C vals h u || evalSlice C vals h v

def walkGate (C : SliceCirc) : Nat → List Bool → Nat
  | g, [] => g
  | g, dir :: rest =>
    match C.gate g with
    | .notG u => walkGate C u rest
    | .andG u v => walkGate C (if dir then v else u) rest
    | .orG u v => walkGate C (if dir then v else u) rest
    | _ => walkGate C g rest

theorem walkGate_append (C : SliceCirc) (g : Nat) (p q : List Bool) :
    walkGate C g (p ++ q) = walkGate C (walkGate C g p) q := by
  induction p generalizing g with
  | nil => rfl
  | cons dir rest ih =>
    simp only [List.cons_append, walkGate]
    cases C.gate g with
    | const0 => exact ih g
    | const1 => exact ih g
    | inp _ => exact ih g
    | notG u => exact ih u
    | andG u v => exact ih (if dir then v else u)
    | orG u v => exact ih (if dir then v else u)

theorem walkGate_snoc_not (C : SliceCirc) (root : Nat) (p : List Bool) {u : Nat}
    (hg : C.gate (walkGate C root p) = .notG u) :
    walkGate C root (p ++ [false]) = u := by
  rw [walkGate_append]; simp [walkGate, hg]

theorem walkGate_snoc_and (C : SliceCirc) (root : Nat) (p : List Bool) {u v : Nat}
    (hg : C.gate (walkGate C root p) = .andG u v) :
    walkGate C root (p ++ [false]) = u ∧ walkGate C root (p ++ [true]) = v := by
  constructor <;> (rw [walkGate_append]; simp [walkGate, hg])

theorem walkGate_snoc_or (C : SliceCirc) (root : Nat) (p : List Bool) {u v : Nat}
    (hg : C.gate (walkGate C root p) = .orG u v) :
    walkGate C root (p ++ [false]) = u ∧ walkGate C root (p ++ [true]) = v := by
  constructor <;> (rw [walkGate_append]; simp [walkGate, hg])

private theorem append_singleton_inj {p q : List Bool} {b₁ b₂ : Bool}
    (h : p ++ [b₁] = q ++ [b₂]) : p = q ∧ b₁ = b₂ := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => simp at h; exact ⟨rfl, h⟩
    | cons _ t =>
      cases t <;> simp at h
  | cons a p ih =>
    cases q with
    | nil =>
      cases p <;> simp at h
    | cons c q =>
      simp only [List.cons_append, List.cons.injEq] at h
      rcases ih h.2 with ⟨hp, hb⟩
      exact ⟨by rw [h.1, hp], hb⟩

inductive CVert where
  | eval (p : List Bool) (ctx : List Bool) : CVert
  | ret (p : List Bool) (ctx : List Bool) (b : Bool) : CVert
  deriving DecidableEq

/-- Exact memoryless finite DFS graph (zero auxiliary stack; size <= O(3^H),
    hence polynomial in N for H = c log N) for a depth-H fan-in-2 Boolean
    circuit with NOT, AND, OR, CONST, and INP gates. -/
inductive CDfsReach (C : SliceCirc) (vals : Nat → Bool) (root H : Nat) :
    CVert → CVert → Prop where
  | refl (v : CVert) : CDfsReach C vals root H v v
  | trans {v₁ v₂ v₃ : CVert}
      (h1 : CDfsReach C vals root H v₁ v₂)
      (h2 : CDfsReach C vals root H v₂ v₃) :
      CDfsReach C vals root H v₁ v₃
  | leaf (p ctx : List Bool) (hp : p.length = H) (b : Bool)
      (hb : vals (walkGate C root p) = b) :
      CDfsReach C vals root H (.eval p ctx) (.ret p ctx b)
  | c0 (p ctx : List Bool) (hp : p.length < H)
      (hg : C.gate (walkGate C root p) = .const0) :
      CDfsReach C vals root H (.eval p ctx) (.ret p ctx false)
  | c1 (p ctx : List Bool) (hp : p.length < H)
      (hg : C.gate (walkGate C root p) = .const1) :
      CDfsReach C vals root H (.eval p ctx) (.ret p ctx true)
  | inp (p ctx : List Bool) (hp : p.length < H) (v : Nat) (b : Bool)
      (hg : C.gate (walkGate C root p) = .inp v) (hb : vals v = b) :
      CDfsReach C vals root H (.eval p ctx) (.ret p ctx b)
  | notDown (p ctx : List Bool) (hp : p.length < H) (u : Nat)
      (hg : C.gate (walkGate C root p) = .notG u) :
      CDfsReach C vals root H (.eval p ctx) (.eval (p ++ [false]) ctx)
  | notUp (p ctx : List Bool) (hp : p.length < H) (u : Nat) (b : Bool)
      (hg : C.gate (walkGate C root p) = .notG u) :
      CDfsReach C vals root H (.ret (p ++ [false]) ctx b) (.ret p ctx (!b))
  | binDownL (p ctx : List Bool) (hp : p.length < H) (u v : Nat)
      (hg : C.gate (walkGate C root p) = .andG u v ∨ C.gate (walkGate C root p) = .orG u v) :
      CDfsReach C vals root H (.eval p ctx) (.eval (p ++ [false]) ctx)
  | binStepR (p ctx : List Bool) (hp : p.length < H) (u v : Nat) (b₁ : Bool)
      (hg : C.gate (walkGate C root p) = .andG u v ∨ C.gate (walkGate C root p) = .orG u v) :
      CDfsReach C vals root H (.ret (p ++ [false]) ctx b₁) (.eval (p ++ [true]) (b₁ :: ctx))
  | andUp (p ctx : List Bool) (hp : p.length < H) (u v : Nat) (b₁ b₂ : Bool)
      (hg : C.gate (walkGate C root p) = .andG u v) :
      CDfsReach C vals root H (.ret (p ++ [true]) (b₁ :: ctx) b₂) (.ret p ctx (b₁ && b₂))
  | orUp (p ctx : List Bool) (hp : p.length < H) (u v : Nat) (b₁ b₂ : Bool)
      (hg : C.gate (walkGate C root p) = .orG u v) :
      CDfsReach C vals root H (.ret (p ++ [true]) (b₁ :: ctx) b₂) (.ret p ctx (b₁ || b₂))

theorem cdfs_completeness (C : SliceCirc) (vals : Nat → Bool) (root H : Nat) :
    ∀ rem p ctx, p.length + rem = H →
      CDfsReach C vals root H (.eval p ctx)
        (.ret p ctx (evalSlice C vals rem (walkGate C root p))) := by
  intro rem
  induction rem with
  | zero =>
    intro p ctx hsum
    exact CDfsReach.leaf p ctx (by omega) _ rfl
  | succ rem ih =>
    intro p ctx hsum
    have hlt : p.length < H := by omega
    simp only [evalSlice]
    cases hg : C.gate (walkGate C root p) with
    | const0 => exact CDfsReach.c0 p ctx hlt hg
    | const1 => exact CDfsReach.c1 p ctx hlt hg
    | inp v => exact CDfsReach.inp p ctx hlt v (vals v) hg rfl
    | notG u =>
      have hw := walkGate_snoc_not C root p hg
      have hlen : (p ++ [false]).length + rem = H := by simp; omega
      have hrec := ih (p ++ [false]) ctx hlen
      rw [hw] at hrec
      exact CDfsReach.trans (CDfsReach.notDown p ctx hlt u hg)
        (CDfsReach.trans hrec (CDfsReach.notUp p ctx hlt u _ hg))
    | andG u v =>
      rcases walkGate_snoc_and C root p hg with ⟨hwL, hwR⟩
      have hlenL : (p ++ [false]).length + rem = H := by simp; omega
      have hlenR : (p ++ [true]).length + rem = H := by simp; omega
      have hL := ih (p ++ [false]) ctx hlenL; rw [hwL] at hL
      let b₁ := evalSlice C vals rem u
      have hR := ih (p ++ [true]) (b₁ :: ctx) hlenR; rw [hwR] at hR
      exact CDfsReach.trans (CDfsReach.binDownL p ctx hlt u v (Or.inl hg))
        (CDfsReach.trans hL
          (CDfsReach.trans (CDfsReach.binStepR p ctx hlt u v b₁ (Or.inl hg))
            (CDfsReach.trans hR
              (CDfsReach.andUp p ctx hlt u v b₁ _ hg))))
    | orG u v =>
      rcases walkGate_snoc_or C root p hg with ⟨hwL, hwR⟩
      have hlenL : (p ++ [false]).length + rem = H := by simp; omega
      have hlenR : (p ++ [true]).length + rem = H := by simp; omega
      have hL := ih (p ++ [false]) ctx hlenL; rw [hwL] at hL
      let b₁ := evalSlice C vals rem u
      have hR := ih (p ++ [true]) (b₁ :: ctx) hlenR; rw [hwR] at hR
      exact CDfsReach.trans (CDfsReach.binDownL p ctx hlt u v (Or.inr hg))
        (CDfsReach.trans hL
          (CDfsReach.trans (CDfsReach.binStepR p ctx hlt u v b₁ (Or.inr hg))
            (CDfsReach.trans hR
              (CDfsReach.orUp p ctx hlt u v b₁ _ hg))))

inductive GoodCtx (C : SliceCirc) (vals : Nat → Bool) (root H : Nat) :
    List Bool → List Bool → Prop where
  | nil : GoodCtx C vals root H [] []
  | stepNot {p ctx : List Bool} {gu : Nat}
      (h : GoodCtx C vals root H p ctx)
      (hp : p.length < H)
      (hg : C.gate (walkGate C root p) = .notG gu) :
      GoodCtx C vals root H (p ++ [false]) ctx
  | stepL {p ctx : List Bool} {u v : Nat}
      (h : GoodCtx C vals root H p ctx)
      (hp : p.length < H)
      (hg : C.gate (walkGate C root p) = .andG u v ∨ C.gate (walkGate C root p) = .orG u v) :
      GoodCtx C vals root H (p ++ [false]) ctx
  | stepR {p ctx : List Bool} {u v : Nat}
      (h : GoodCtx C vals root H p ctx)
      (hp : p.length < H)
      (hg : C.gate (walkGate C root p) = .andG u v ∨ C.gate (walkGate C root p) = .orG u v) :
      GoodCtx C vals root H (p ++ [true])
        (evalSlice C vals (H - (p ++ [false]).length) u :: ctx)

private theorem goodCtx_snoc_inv_not {C : SliceCirc} {vals : Nat → Bool} {root H : Nat}
    {p ctx : List Bool} {u : Nat}
    (hg : C.gate (walkGate C root p) = .notG u)
    (h : GoodCtx C vals root H (p ++ [false]) ctx) :
    GoodCtx C vals root H p ctx := by
  have aux : ∀ q c, GoodCtx C vals root H q c → q = p ++ [false] → c = ctx →
      GoodCtx C vals root H p ctx := by
    intro q c hq heq hc
    cases hq with
    | nil => simp at heq
    | stepNot h' _ _ =>
      have hp_eq := (append_singleton_inj heq).1
      rw [← hp_eq, ← hc]; exact h'
    | stepL _ _ hg' =>
      have hp_eq := (append_singleton_inj heq).1
      rw [← hp_eq] at hg
      rcases hg' with hg' | hg' <;> rw [hg] at hg' <;> cases hg'
    | stepR _ _ _ =>
      have hb := (append_singleton_inj heq).2; cases hb
  exact aux (p ++ [false]) ctx h rfl rfl

private theorem goodCtx_snoc_inv_L {C : SliceCirc} {vals : Nat → Bool} {root H : Nat}
    {p ctx : List Bool} {u v : Nat}
    (hg : C.gate (walkGate C root p) = .andG u v ∨ C.gate (walkGate C root p) = .orG u v)
    (h : GoodCtx C vals root H (p ++ [false]) ctx) :
    GoodCtx C vals root H p ctx := by
  have aux : ∀ q c, GoodCtx C vals root H q c → q = p ++ [false] → c = ctx →
      GoodCtx C vals root H p ctx := by
    intro q c hq heq hc
    cases hq with
    | nil => simp at heq
    | stepNot _ _ hg' =>
      have hp_eq := (append_singleton_inj heq).1
      rw [← hp_eq] at hg
      rcases hg with hg | hg <;> rw [hg'] at hg <;> cases hg
    | stepL h' _ _ =>
      have hp_eq := (append_singleton_inj heq).1
      rw [← hp_eq, ← hc]; exact h'
    | stepR _ _ _ =>
      have hb := (append_singleton_inj heq).2; cases hb
  exact aux (p ++ [false]) ctx h rfl rfl

private theorem goodCtx_snoc_inv_R {C : SliceCirc} {vals : Nat → Bool} {root H : Nat}
    {p ctx : List Bool} {u v : Nat} {b₁ : Bool}
    (hg : C.gate (walkGate C root p) = .andG u v ∨ C.gate (walkGate C root p) = .orG u v)
    (h : GoodCtx C vals root H (p ++ [true]) (b₁ :: ctx)) :
    GoodCtx C vals root H p ctx ∧ b₁ = evalSlice C vals (H - (p ++ [false]).length) u := by
  have aux : ∀ q c, GoodCtx C vals root H q c → q = p ++ [true] → c = b₁ :: ctx →
      GoodCtx C vals root H p ctx ∧ b₁ = evalSlice C vals (H - (p ++ [false]).length) u := by
    intro q c hq heq hc
    cases hq with
    | nil => simp at heq
    | stepNot _ _ _ =>
      have hb := (append_singleton_inj heq).2; cases hb
    | stepL _ _ _ =>
      have hb := (append_singleton_inj heq).2; cases hb
    | @stepR p' ctx' u' v' h' _ hg' =>
      have hp_eq := (append_singleton_inj heq).1
      cases hc
      rw [← hp_eq] at hg
      have hu : u = u' := by
        rcases hg with hg | hg <;> rcases hg' with hg' | hg' <;> rw [hg] at hg' <;> cases hg' <;> rfl
      subst hu; subst hp_eq
      exact ⟨h', rfl⟩
  exact aux (p ++ [true]) (b₁ :: ctx) h rfl rfl

private def GoodVert (C : SliceCirc) (vals : Nat → Bool) (root H : Nat) : CVert → Prop
  | .eval p ctx => GoodCtx C vals root H p ctx
  | .ret p ctx b =>
    GoodCtx C vals root H p ctx ∧ b = evalSlice C vals (H - p.length) (walkGate C root p)

theorem cdfs_preserves_good (C : SliceCirc) (vals : Nat → Bool) (root H : Nat)
    {v w : CVert} (hr : CDfsReach C vals root H v w) :
    GoodVert C vals root H v → GoodVert C vals root H w := by
  induction hr with
  | refl _ => exact id
  | trans _ _ ih1 ih2 => intro hv; exact ih2 (ih1 hv)
  | leaf p ctx hp b hb =>
    intro hv
    refine ⟨hv, ?_⟩
    have h0 : H - p.length = 0 := by omega
    simp only [h0, evalSlice, hb]
  | c0 p ctx hp hg =>
    intro hv
    refine ⟨hv, ?_⟩
    have hpos : H - p.length = (H - p.length - 1) + 1 := by omega
    rw [hpos]; simp only [evalSlice, hg]
  | c1 p ctx hp hg =>
    intro hv
    refine ⟨hv, ?_⟩
    have hpos : H - p.length = (H - p.length - 1) + 1 := by omega
    rw [hpos]; simp only [evalSlice, hg]
  | inp p ctx hp v b hg hb =>
    intro hv
    refine ⟨hv, ?_⟩
    have hpos : H - p.length = (H - p.length - 1) + 1 := by omega
    rw [hpos]; simp only [evalSlice, hg, hb]
  | notDown p ctx hp u hg =>
    intro hv
    exact GoodCtx.stepNot hv hp hg
  | notUp p ctx hp u b hg =>
    rintro ⟨hctx, hb⟩
    have hctx' := goodCtx_snoc_inv_not hg hctx
    refine ⟨hctx', ?_⟩
    have hpos : H - p.length = (H - (p ++ [false]).length) + 1 := by simp; omega
    simp only [hpos, evalSlice, hg, hb, walkGate_snoc_not C root p hg]
  | binDownL p ctx hp u v hg =>
    intro hv
    exact GoodCtx.stepL hv hp hg
  | binStepR p ctx hp u v b₁ hg =>
    rintro ⟨hctx, hb₁⟩
    have hctx' := goodCtx_snoc_inv_L hg hctx
    have hwL : walkGate C root (p ++ [false]) = u := by
      rcases hg with hg | hg
      · exact (walkGate_snoc_and C root p hg).1
      · exact (walkGate_snoc_or C root p hg).1
    rw [hwL] at hb₁
    subst hb₁
    exact GoodCtx.stepR hctx' hp hg
  | andUp p ctx hp u v b₁ b₂ hg =>
    rintro ⟨hctx, hb₂⟩
    rcases goodCtx_snoc_inv_R (Or.inl hg) hctx with ⟨hctx', hb₁⟩
    refine ⟨hctx', ?_⟩
    have hwR := (walkGate_snoc_and C root p hg).2
    rw [hwR] at hb₂
    have hpos : H - p.length = (H - (p ++ [true]).length) + 1 := by simp; omega
    have hlen_eq : (p ++ [false]).length = (p ++ [true]).length := by simp
    simp only [hpos, evalSlice, hg, hb₁, hb₂, hlen_eq]
  | orUp p ctx hp u v b₁ b₂ hg =>
    rintro ⟨hctx, hb₂⟩
    rcases goodCtx_snoc_inv_R (Or.inr hg) hctx with ⟨hctx', hb₁⟩
    refine ⟨hctx', ?_⟩
    have hwR := (walkGate_snoc_or C root p hg).2
    rw [hwR] at hb₂
    have hpos : H - p.length = (H - (p ++ [true]).length) + 1 := by simp; omega
    have hlen_eq : (p ++ [false]).length = (p ++ [true]).length := by simp
    simp only [hpos, evalSlice, hg, hb₁, hb₂, hlen_eq]

theorem dfs_slice_sound_and_complete (C : SliceCirc) (vals : Nat → Bool) (root H : Nat) (b : Bool) :
    CDfsReach C vals root H (.eval [] []) (.ret [] [] b) ↔
    evalSlice C vals H root = b := by
  constructor
  · intro hr
    have hgood := cdfs_preserves_good C vals root H hr GoodCtx.nil
    simpa [GoodVert, walkGate] using hgood.2.symm
  · intro hb
    have hc := cdfs_completeness C vals root H H [] [] (by simp)
    simpa [walkGate, hb] using hc

theorem dfs_slice_unique_value (C : SliceCirc) (vals : Nat → Bool) (root H : Nat) :
    (CDfsReach C vals root H (.eval [] []) (.ret [] [] true) ∨
     CDfsReach C vals root H (.eval [] []) (.ret [] [] false)) ∧
    ¬ (CDfsReach C vals root H (.eval [] []) (.ret [] [] true) ∧
       CDfsReach C vals root H (.eval [] []) (.ret [] [] false)) := by
  constructor
  · cases hval : evalSlice C vals H root with
    | true => exact Or.inl ((dfs_slice_sound_and_complete C vals root H true).mpr hval)
    | false => exact Or.inr ((dfs_slice_sound_and_complete C vals root H false).mpr hval)
  · rintro ⟨ht, hf⟩
    have h1 := (dfs_slice_sound_and_complete C vals root H true).mp ht
    have h2 := (dfs_slice_sound_and_complete C vals root H false).mp hf
    rw [h1] at h2; cases h2

#print axioms LayeredMagma.liftShape_hs
#print axioms LayeredMagma.r9_spine_hs_bound
#print axioms LayeredMagma.ac_soundness
#print axioms LayeredMagma.ac_completeness_hs_bound
#print axioms LayeredMagma.ac_magma_equiv
#print axioms LayeredMagma.lg_soundness
#print axioms LayeredMagma.lg_completeness_hs_bound
#print axioms LayeredMagma.lg_magma_equiv
#print axioms LayeredMagma.cdfs_completeness
#print axioms LayeredMagma.cdfs_preserves_good
#print axioms LayeredMagma.dfs_slice_sound_and_complete
#print axioms LayeredMagma.dfs_slice_unique_value

end LayeredMagma
