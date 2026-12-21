import Std
/- No mathlib. Standalone formalization for SCPmath Phase 3 repair:
   - Acyclic circuits with constants, positive/negative input literals, binary AND,
     and unbounded fan-in OR (with arbitrary sharing, fan-out, and duplicates).
   - Conflict-free total single-valued GEN magma encoding via disjoint carrier
     {bot, gate g, sel g, tag g, wire g}.
   - Soundness, completeness with exact HS <= andDepth(g) + 1 bound, and full
     equivalence InGen C x (gate g) <-> evalGate C x g = true.
   - Phase 2 liftShape HS shift (+1, giving <= andDepth + 2) and left-spine
     repetition bound (giving <= andDepth + 3).
   - Verification of the original 4-input circuit on the reviewer counterexample
     x = (1, 0, 0, 0) (true, InGen, HS <= 2) and all-false x = (0, 0, 0, 0). -/
namespace SacMagma
set_option maxHeartbeats 2000000

def hsStep (a b : Nat) : Nat :=
  if a = b then a + 1 else max a b

theorem hsStep_le_max_succ (a b : Nat) : hsStep a b ≤ max a (b + 1) := by
  unfold hsStep; split <;> omega

theorem hsStep_le_iff (a b k : Nat) :
    hsStep a b ≤ k ↔ 1 ≤ k ∧ a ≤ k ∧ b ≤ k ∧ (a < k ∨ b < k) := by
  unfold hsStep; split <;> omega

inductive Gate (n : Nat) where
  | const0 : Gate n
  | const1 : Gate n
  | posIn (i : Fin n) : Gate n
  | negIn (i : Fin n) : Gate n
  | andG (u v : Nat) : Gate n
  | orG (us : List Nat) : Gate n
  deriving DecidableEq

structure Circuit (n : Nat) where
  gates : List (Gate n)

def Acyclic {n : Nat} (C : Circuit n) : Prop :=
  ∀ g, g < C.gates.length →
    match C.gates[g]? with
    | some (.andG u v) => u < g ∧ v < g
    | some (.orG us) => ∀ u ∈ us, u < g
    | _ => True

def evalGateAux {n : Nat} (C : Circuit n) (x : Fin n → Bool) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, g =>
    match C.gates[g]? with
    | some .const0 => false
    | some .const1 => true
    | some (.posIn i) => x i
    | some (.negIn i) => !(x i)
    | some (.andG u v) => evalGateAux C x fuel u && evalGateAux C x fuel v
    | some (.orG us) => us.any (fun u => evalGateAux C x fuel u)
    | none => false

def evalGate {n : Nat} (C : Circuit n) (x : Fin n → Bool) (g : Nat) : Bool :=
  evalGateAux C x (g + 1) g

private theorem list_getElem?_some_lt {α : Type} {l : List α} {g : Nat} {a : α}
    (h : l[g]? = some a) : g < l.length := by
  induction l generalizing g with
  | nil => simp at h
  | cons hd tl ih =>
    cases g with
    | zero => simp
    | succ g' =>
      simp only [List.getElem?_cons_succ] at h
      simp only [List.length_cons]
      have := ih h
      omega

private theorem any_congr_mem {α : Type} (l : List α) (f₁ f₂ : α → Bool)
    (h : ∀ a ∈ l, f₁ a = f₂ a) : l.any f₁ = l.any f₂ := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.any_cons]
    rw [h a (by simp), ih (fun b hb => h b (by simp [hb]))]

private theorem any_eq_true_iff {α : Type} (l : List α) (f : α → Bool) :
    l.any f = true ↔ ∃ a ∈ l, f a = true := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.any_cons, Bool.or_eq_true, ih, List.mem_cons]
    constructor
    · rintro (ha | ⟨b, hb, hfb⟩)
      · exact ⟨a, Or.inl rfl, ha⟩
      · exact ⟨b, Or.inr hb, hfb⟩
    · rintro ⟨b, rfl | hb, hfb⟩
      · exact Or.inl hfb
      · exact Or.inr ⟨b, hb, hfb⟩

theorem evalGateAux_irrel {n : Nat} (C : Circuit n) (x : Fin n → Bool) (hacyc : Acyclic C) :
    ∀ f₁ f₂ g, g < C.gates.length → g < f₁ → g < f₂ →
      evalGateAux C x f₁ g = evalGateAux C x f₂ g := by
  intro f₁
  induction f₁ with
  | zero => intro _ _ _ hf1; omega
  | succ f₁ ih =>
    intro f₂ g hg hf1 hf2
    cases f₂ with
    | zero => omega
    | succ f₂ =>
      have ha := hacyc g hg
      simp only [evalGateAux]
      cases hget : C.gates[g]? with
      | none => rfl
      | some gate =>
        rw [hget] at ha
        cases gate with
        | const0 => rfl
        | const1 => rfl
        | posIn _ => rfl
        | negIn _ => rfl
        | andG u v =>
          dsimp only at ha
          have h1 := ih f₂ u (by omega) (by omega) (by omega)
          have h2 := ih f₂ v (by omega) (by omega) (by omega)
          simp only [h1, h2]
        | orG us =>
          exact any_congr_mem us _ _ (fun u hu =>
            have hlt := ha u hu
            ih f₂ u (by omega) (by omega) (by omega))

theorem evalGate_andG {n : Nat} (C : Circuit n) (x : Fin n → Bool) (hacyc : Acyclic C)
    {g u v : Nat} (hget : C.gates[g]? = some (.andG u v)) :
    evalGate C x g = (evalGate C x u && evalGate C x v) := by
  have hg : g < C.gates.length := list_getElem?_some_lt hget
  have ha := hacyc g hg
  rw [hget] at ha; dsimp only at ha
  have hlhs : evalGate C x g = (evalGateAux C x g u && evalGateAux C x g v) := by
    simp [evalGate, evalGateAux, hget]
  have h1 := evalGateAux_irrel C x hacyc g (u + 1) u (by omega) ha.1 (by omega)
  have h2 := evalGateAux_irrel C x hacyc g (v + 1) v (by omega) ha.2 (by omega)
  rw [hlhs, h1, h2]
  rfl

theorem evalGate_orG {n : Nat} (C : Circuit n) (x : Fin n → Bool) (hacyc : Acyclic C)
    {g : Nat} {us : List Nat} (hget : C.gates[g]? = some (.orG us)) :
    evalGate C x g = us.any (fun u => evalGate C x u) := by
  have hg : g < C.gates.length := list_getElem?_some_lt hget
  have ha := hacyc g hg
  rw [hget] at ha; dsimp only at ha
  unfold evalGate
  simp only [evalGateAux, hget]
  exact any_congr_mem us _ _ (fun u hu =>
    have hlt := ha u hu
    evalGateAux_irrel C x hacyc g (u + 1) u (by omega) hlt (by omega))

def listMax (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | u :: us => max (f u) (listMax f us)

theorem listMax_ge_of_mem (f : Nat → Nat) {u : Nat} {us : List Nat} (hu : u ∈ us) :
    f u ≤ listMax f us := by
  induction us with
  | nil => simp at hu
  | cons a t ih =>
    simp only [List.mem_cons] at hu
    simp only [listMax]
    rcases hu with rfl | ht
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih ht) (Nat.le_max_right _ _)

theorem listMax_congr_mem (l : List Nat) (f₁ f₂ : Nat → Nat)
    (h : ∀ u ∈ l, f₁ u = f₂ u) : listMax f₁ l = listMax f₂ l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [listMax]
    rw [h a (by simp), ih (fun b hb => h b (by simp [hb]))]

def andDepthAux {n : Nat} (C : Circuit n) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, g =>
    match C.gates[g]? with
    | some (.andG u v) => 1 + max (andDepthAux C fuel u) (andDepthAux C fuel v)
    | some (.orG us) => listMax (andDepthAux C fuel) us
    | _ => 0

def andDepth {n : Nat} (C : Circuit n) (g : Nat) : Nat :=
  andDepthAux C (g + 1) g

theorem andDepthAux_irrel {n : Nat} (C : Circuit n) (hacyc : Acyclic C) :
    ∀ f₁ f₂ g, g < C.gates.length → g < f₁ → g < f₂ →
      andDepthAux C f₁ g = andDepthAux C f₂ g := by
  intro f₁
  induction f₁ with
  | zero => intro _ _ _ hf1; omega
  | succ f₁ ih =>
    intro f₂ g hg hf1 hf2
    cases f₂ with
    | zero => omega
    | succ f₂ =>
      have ha := hacyc g hg
      simp only [andDepthAux]
      cases hget : C.gates[g]? with
      | none => rfl
      | some gate =>
        rw [hget] at ha
        cases gate with
        | const0 => rfl
        | const1 => rfl
        | posIn _ => rfl
        | negIn _ => rfl
        | andG u v =>
          dsimp only at ha ⊢
          rw [ih f₂ u (by omega) (by omega) (by omega),
              ih f₂ v (by omega) (by omega) (by omega)]
        | orG us =>
          exact listMax_congr_mem us _ _ (fun u hu =>
            have hlt := ha u hu
            ih f₂ u (by omega) (by omega) (by omega))

theorem andDepth_andG {n : Nat} (C : Circuit n) (hacyc : Acyclic C)
    {g u v : Nat} (hget : C.gates[g]? = some (.andG u v)) :
    andDepth C g = 1 + max (andDepth C u) (andDepth C v) := by
  have hg : g < C.gates.length := list_getElem?_some_lt hget
  have ha := hacyc g hg
  rw [hget] at ha; dsimp only at ha
  have hlhs : andDepth C g = 1 + max (andDepthAux C g u) (andDepthAux C g v) := by
    simp [andDepth, andDepthAux, hget]
  have h1 := andDepthAux_irrel C hacyc g (u + 1) u (by omega) ha.1 (by omega)
  have h2 := andDepthAux_irrel C hacyc g (v + 1) v (by omega) ha.2 (by omega)
  rw [hlhs, h1, h2]
  rfl

theorem andDepth_orG {n : Nat} (C : Circuit n) (hacyc : Acyclic C)
    {g : Nat} {us : List Nat} (hget : C.gates[g]? = some (.orG us)) :
    andDepth C g = listMax (andDepth C) us := by
  have hg : g < C.gates.length := list_getElem?_some_lt hget
  have ha := hacyc g hg
  rw [hget] at ha; dsimp only at ha
  unfold andDepth
  simp only [andDepthAux, hget]
  exact listMax_congr_mem us _ _ (fun u hu =>
    have hlt := ha u hu
    andDepthAux_irrel C hacyc g (u + 1) u (by omega) hlt (by omega))

/-! ## Disjoint single-valued GEN magma encoding -/

inductive Elem where
  | bot : Elem
  | gate (g : Nat) : Elem
  | sel (g : Nat) : Elem
  | tag (g : Nat) : Elem
  | wire (g : Nat) : Elem
  deriving DecidableEq

def inBase {n : Nat} (C : Circuit n) (x : Fin n → Bool) : Elem → Bool
  | .gate g =>
    match C.gates[g]? with
    | some .const1 => true
    | some (.posIn i) => x i
    | some (.negIn i) => !(x i)
    | _ => false
  | .sel g =>
    match C.gates[g]? with
    | some (.orG _) => true
    | _ => false
  | .tag g =>
    match C.gates[g]? with
    | some (.andG _ _) => true
    | _ => false
  | _ => false

def mul {n : Nat} (C : Circuit n) : Elem → Elem → Elem
  | .gate u, .sel g =>
    match C.gates[g]? with
    | some (.orG us) => if decide (u ∈ us) then .gate g else .bot
    | _ => .bot
  | .gate u, .tag g =>
    match C.gates[g]? with
    | some (.andG u' _) => if u = u' then .wire g else .bot
    | _ => .bot
  | .wire g, .gate v =>
    match C.gates[g]? with
    | some (.andG _ v') => if v = v' then .gate g else .bot
    | _ => .bot
  | _, _ => .bot

inductive InGen {n : Nat} (C : Circuit n) (x : Fin n → Bool) : Elem → Prop where
  | base {e : Elem} : inBase C x e = true → InGen C x e
  | step {a b : Elem} : InGen C x a → InGen C x b → InGen C x (mul C a b)

inductive GenTree where
  | leaf (e : Elem) : GenTree
  | node (l r : GenTree) : GenTree

def GenTree.hs : GenTree → Nat
  | .leaf _ => 0
  | .node l r => hsStep l.hs r.hs

def GenTree.validBase {n : Nat} (C : Circuit n) (x : Fin n → Bool) : GenTree → Prop
  | .leaf e => inBase C x e = true
  | .node l r => l.validBase C x ∧ r.validBase C x

def GenTree.eval {n : Nat} (C : Circuit n) : GenTree → Elem
  | .leaf e => e
  | .node l r => mul C (l.eval C) (r.eval C)

theorem genTree_to_inGen {n : Nat} (C : Circuit n) (x : Fin n → Bool) (t : GenTree)
    (hv : t.validBase C x) : InGen C x (t.eval C) := by
  induction t with
  | leaf e => exact InGen.base hv
  | node l r ihl ihr => exact InGen.step (ihl hv.1) (ihr hv.2)

private theorem soundness_aux {n : Nat} (C : Circuit n) (x : Fin n → Bool) (hacyc : Acyclic C)
    {e : Elem} (h : InGen C x e) :
    (∀ g, e = .gate g → g < C.gates.length ∧ evalGate C x g = true) ∧
    (∀ g, e = .wire g → ∃ u v, C.gates[g]? = some (.andG u v) ∧
      g < C.gates.length ∧ evalGate C x u = true) := by
  induction h with
  | @base e hb =>
    cases e with
    | bot => simp [inBase] at hb
    | sel _ => constructor <;> (intro _ he; cases he)
    | tag _ => constructor <;> (intro _ he; cases he)
    | wire _ => simp [inBase] at hb
    | gate g =>
      refine ⟨fun g' he => ?_, fun _ he => by cases he⟩
      cases he
      simp only [inBase] at hb
      cases hget : C.gates[g]? with
      | none => simp [hget] at hb
      | some gate =>
        rw [hget] at hb
        have hg : g < C.gates.length := list_getElem?_some_lt hget
        refine ⟨hg, ?_⟩
        cases gate with
        | const0 => simp at hb
        | const1 => simp [evalGate, evalGateAux, hget]
        | posIn i => simp [evalGate, evalGateAux, hget]; simpa using hb
        | negIn i => simp [evalGate, evalGateAux, hget]; simpa using hb
        | andG _ _ => simp at hb
        | orG _ => simp at hb
  | @step a b _ _ iha ihb =>
    cases a with
    | bot => constructor <;> (intro _ he; simp [mul] at he)
    | sel _ => constructor <;> (intro _ he; simp [mul] at he)
    | tag _ => constructor <;> (intro _ he; simp [mul] at he)
    | gate u =>
      cases b with
      | bot => constructor <;> (intro _ he; simp [mul] at he)
      | gate _ => constructor <;> (intro _ he; simp [mul] at he)
      | wire _ => constructor <;> (intro _ he; simp [mul] at he)
      | sel g =>
        simp only [mul]
        cases hget : C.gates[g]? with
        | none => constructor <;> (intro _ he; cases he)
        | some gate =>
          cases gate with
          | orG us =>
            by_cases hm : u ∈ us
            · simp only [hm, decide_true, ite_true]
              refine ⟨fun g' he => ?_, fun _ he => by cases he⟩
              cases he
              have hg := list_getElem?_some_lt hget
              have hu := (iha.1 u rfl).2
              refine ⟨hg, ?_⟩
              rw [evalGate_orG C x hacyc hget]
              exact (any_eq_true_iff us _).mpr ⟨u, hm, hu⟩
            · simp only [hm, decide_false, ite_false]
              constructor <;> (intro _ he; cases he)
          | _ => constructor <;> (intro _ he; cases he)
      | tag g =>
        simp only [mul]
        cases hget : C.gates[g]? with
        | none => constructor <;> (intro _ he; cases he)
        | some gate =>
          cases gate with
          | andG u' v' =>
            by_cases heq : u = u'
            · subst heq
              simp only [ite_true]
              refine ⟨(fun _ he => by cases he), fun g' he => ?_⟩
              cases he
              have hg := list_getElem?_some_lt hget
              have hu := (iha.1 u rfl).2
              exact ⟨u, v', hget, hg, hu⟩
            · simp only [heq, ite_false]
              constructor <;> (intro _ he; cases he)
          | _ => constructor <;> (intro _ he; cases he)
    | wire g =>
      cases b with
      | gate v =>
        simp only [mul]
        cases hget : C.gates[g]? with
        | none => constructor <;> (intro _ he; cases he)
        | some gate =>
          cases gate with
          | andG u' v' =>
            by_cases heq : v = v'
            · subst heq
              simp only [ite_true]
              refine ⟨fun g' he => ?_, fun _ he => by cases he⟩
              cases he
              obtain ⟨u, v0, hget', hg, hu⟩ := iha.2 g rfl
              rw [hget] at hget'
              have heq_g : Gate.andG u' v = Gate.andG u v0 := Option.some.inj hget'
              cases heq_g
              have hv := (ihb.1 v rfl).2
              refine ⟨hg, ?_⟩
              rw [evalGate_andG C x hacyc hget, hu, hv]
              rfl
            · simp only [heq, ite_false]
              constructor <;> (intro _ he; cases he)
          | _ => constructor <;> (intro _ he; cases he)
      | _ => constructor <;> (intro _ he; simp [mul] at he)

theorem soundness {n : Nat} (C : Circuit n) (x : Fin n → Bool) (hacyc : Acyclic C)
    {g : Nat} (hin : InGen C x (.gate g)) :
    g < C.gates.length ∧ evalGate C x g = true :=
  (soundness_aux C x hacyc hin).1 g rfl

theorem completeness_with_hs_bound {n : Nat} (C : Circuit n) (x : Fin n → Bool)
    (hacyc : Acyclic C) :
    ∀ g, g < C.gates.length → evalGate C x g = true →
      ∃ t : GenTree, t.validBase C x ∧ t.eval C = .gate g ∧ t.hs ≤ andDepth C g + 1 := by
  intro g
  have aux : ∀ bound, ∀ g, g ≤ bound → g < C.gates.length → evalGate C x g = true →
      ∃ t : GenTree, t.validBase C x ∧ t.eval C = .gate g ∧ t.hs ≤ andDepth C g + 1 := by
    intro bound
    induction bound with
    | zero =>
      intro g hle hg hev
      have hg0 : g = 0 := by omega
      subst hg0
      have ha := hacyc 0 hg
      cases hget : C.gates[0]? with
      | none => simp [evalGate, evalGateAux, hget] at hev
      | some gate =>
        rw [hget] at ha
        cases gate with
        | const0 => simp [evalGate, evalGateAux, hget] at hev
        | const1 =>
          exact ⟨.leaf (.gate 0), by simp [GenTree.validBase, inBase, hget], rfl,
            by simp [GenTree.hs]⟩
        | posIn i =>
          have hxi : x i = true := by simpa [evalGate, evalGateAux, hget] using hev
          exact ⟨.leaf (.gate 0), by simp [GenTree.validBase, inBase, hget, hxi], rfl,
            by simp [GenTree.hs]⟩
        | negIn i =>
          have hxi : !(x i) = true := by simpa [evalGate, evalGateAux, hget] using hev
          have hxf : x i = false := by cases hx : x i <;> simp [hx] at hxi ⊢
          exact ⟨.leaf (.gate 0), by simp [GenTree.validBase, inBase, hget, hxf], rfl,
            by simp [GenTree.hs]⟩
        | andG u _ => dsimp only at ha; omega
        | orG us =>
          rw [evalGate_orG C x hacyc hget] at hev
          obtain ⟨u, hu, _⟩ := (any_eq_true_iff us _).mp hev
          have := ha u hu; omega
    | succ b ih =>
      intro g hle hg hev
      by_cases hprev : g ≤ b
      · exact ih g hprev hg hev
      · have ha := hacyc g hg
        cases hget : C.gates[g]? with
        | none => simp [evalGate, evalGateAux, hget] at hev
        | some gate =>
          rw [hget] at ha
          cases gate with
          | const0 => simp [evalGate, evalGateAux, hget] at hev
          | const1 =>
            exact ⟨.leaf (.gate g), by simp [GenTree.validBase, inBase, hget], rfl,
              by simp [GenTree.hs]⟩
          | posIn i =>
            have hxi : x i = true := by simpa [evalGate, evalGateAux, hget] using hev
            exact ⟨.leaf (.gate g), by simp [GenTree.validBase, inBase, hget, hxi], rfl,
              by simp [GenTree.hs]⟩
          | negIn i =>
            have hxi : !(x i) = true := by simpa [evalGate, evalGateAux, hget] using hev
            have hxf : x i = false := by cases hx : x i <;> simp [hx] at hxi ⊢
            exact ⟨.leaf (.gate g), by simp [GenTree.validBase, inBase, hget, hxf], rfl,
              by simp [GenTree.hs]⟩
          | andG u v =>
            dsimp only at ha
            rw [evalGate_andG C x hacyc hget, Bool.and_eq_true] at hev
            obtain ⟨tu, hvu, heu, hhsu⟩ := ih u (by omega) (by omega) hev.1
            obtain ⟨tv, hvv, hev_t, hhsv⟩ := ih v (by omega) (by omega) hev.2
            have hdep := andDepth_andG C hacyc hget
            let tw : GenTree := .node tu (.leaf (.tag g))
            refine ⟨.node tw tv, ?_, ?_, ?_⟩
            · exact ⟨⟨hvu, by simp [GenTree.validBase, inBase, hget]⟩, hvv⟩
            · simp [GenTree.eval, tw, heu, hev_t, mul, hget]
            · simp only [GenTree.hs, tw]
              have htw : hsStep tu.hs 0 ≤ andDepth C u + 1 :=
                Nat.le_trans (hsStep_le_max_succ tu.hs 0) (by omega)
              have htop := hsStep_le_max_succ (hsStep tu.hs 0) tv.hs
              omega
          | orG us =>
            rw [evalGate_orG C x hacyc hget] at hev
            obtain ⟨u, hu, hevu⟩ := (any_eq_true_iff us _).mp hev
            have hlt := ha u hu
            obtain ⟨tu, hvu, heu, hhsu⟩ := ih u (by omega) (by omega) hevu
            have hdep := andDepth_orG C hacyc hget
            have hdu_le : andDepth C u ≤ andDepth C g := by
              rw [hdep]; exact listMax_ge_of_mem (andDepth C) hu
            refine ⟨.node tu (.leaf (.sel g)), ?_, ?_, ?_⟩
            · exact ⟨hvu, by simp [GenTree.validBase, inBase, hget]⟩
            · simp [GenTree.eval, heu, mul, hget, hu]
            · simp only [GenTree.hs]
              have hstep := hsStep_le_max_succ tu.hs 0
              omega
  exact aux g g (Nat.le_refl g)

theorem sac_magma_equiv {n : Nat} (C : Circuit n) (x : Fin n → Bool) (hacyc : Acyclic C)
    {g : Nat} (hg : g < C.gates.length) :
    InGen C x (.gate g) ↔ evalGate C x g = true := by
  constructor
  · exact fun hin => (soundness C x hacyc hin).2
  · intro hev
    obtain ⟨t, hv, he, _⟩ := completeness_with_hs_bound C x hacyc g hg hev
    rw [← he]
    exact genTree_to_inGen C x t hv

/-! ## Lifting to Phase 2 A(S, *, B, t) and INDEX spine HS bounds -/

inductive LShape where
  | leaf : LShape
  | node : LShape → LShape → LShape
  deriving DecidableEq

def LShape.hs : LShape → Nat
  | .leaf => 0
  | .node l r => hsStep l.hs r.hs

def liftShape : GenTree → LShape
  | .leaf _ => .node .leaf .leaf
  | .node l r => .node (liftShape l) (liftShape r)

theorem liftShape_hs (t : GenTree) : (liftShape t).hs = t.hs + 1 := by
  induction t with
  | leaf _ => rfl
  | node l r ihl ihr =>
    simp only [liftShape, LShape.hs, GenTree.hs, ihl, ihr, hsStep]
    split <;> split <;> omega

def repeatLeftHS (h_side : Nat) : Nat → Nat → Nat
  | 0, h_base => h_base
  | m + 1, h_base => hsStep (repeatLeftHS h_side m h_base) h_side

theorem spine_hs_bound (h_side h_base m : Nat) (h : h_base ≤ h_side + 1) :
    repeatLeftHS h_side m h_base ≤ h_side + 1 := by
  induction m with
  | zero => exact h
  | succ m ih =>
    simp only [repeatLeftHS]
    exact (hsStep_le_iff _ _ (h_side + 1)).mpr ⟨by omega, ih, by omega, Or.inr (by omega)⟩

theorem sac_to_r9_hs_bound {n : Nat} (C : Circuit n) (x : Fin n → Bool) (hacyc : Acyclic C)
    {g : Nat} (hg : g < C.gates.length) (hev : evalGate C x g = true) :
    ∃ t : GenTree, t.validBase C x ∧ t.eval C = .gate g ∧
      t.hs ≤ andDepth C g + 1 ∧
      (liftShape t).hs ≤ andDepth C g + 2 ∧
      ∀ m, repeatLeftHS (liftShape t).hs m 2 ≤ andDepth C g + 3 := by
  obtain ⟨t, hv, he, hhs⟩ := completeness_with_hs_bound C x hacyc g hg hev
  have hl : (liftShape t).hs = t.hs + 1 := liftShape_hs t
  refine ⟨t, hv, he, hhs, by omega, ?_⟩
  intro m
  have hb : 2 ≤ (liftShape t).hs + 1 := by omega
  have hsp := spine_hs_bound (liftShape t).hs 2 m hb
  omega

/-! ## Original 4-input circuit and reviewer counterexample regression -/

def origCircuit : Circuit 4 :=
  { gates := [
      .posIn ⟨0, by decide⟩,    -- 0: x0
      .posIn ⟨1, by decide⟩,    -- 1: x1
      .posIn ⟨2, by decide⟩,    -- 2: x2
      .posIn ⟨3, by decide⟩,    -- 3: x3
      .orG [0, 1, 2, 3],        -- 4: OR1
      .andG 0 2,                -- 5: AND1
      .andG 1 3,                -- 6: AND2
      .orG [5, 6, 0],           -- 7: OR2
      .andG 4 7                 -- 8: TOP
    ] }

theorem origCircuit_acyclic : Acyclic origCircuit := by
  intro g hg
  have : g < 9 := hg
  match g with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => simp [origCircuit]
  | g' + 9 => omega

def xCounter : Fin 4 → Bool := fun i => decide (i.val = 0)
def xAllZero : Fin 4 → Bool := fun _ => false

theorem reviewer_counterexample_verified :
    evalGate origCircuit xCounter 8 = true ∧
    InGen origCircuit xCounter (.gate 8) ∧
    (∃ t : GenTree, t.validBase origCircuit xCounter ∧
      t.eval origCircuit = .gate 8 ∧
      t.hs ≤ andDepth origCircuit 8 + 1 ∧
      t.hs = 2) := by
  have hev : evalGate origCircuit xCounter 8 = true := by decide
  let t4 : GenTree := .node (.leaf (.gate 0)) (.leaf (.sel 4))
  let t7 : GenTree := .node (.leaf (.gate 0)) (.leaf (.sel 7))
  let t8 : GenTree := .node (.node t4 (.leaf (.tag 8))) t7
  have hv : t8.validBase origCircuit xCounter := by
    simp [GenTree.validBase, inBase, origCircuit, xCounter, t8, t7, t4]
  have he : t8.eval origCircuit = .gate 8 := by decide
  have hhs : t8.hs = 2 := by decide
  have hle : t8.hs ≤ andDepth origCircuit 8 + 1 := by decide
  exact ⟨hev, (sac_magma_equiv origCircuit xCounter origCircuit_acyclic (by decide)).mpr hev,
    ⟨t8, hv, he, hle, hhs⟩⟩

theorem origCircuit_all_zero_false :
    evalGate origCircuit xAllZero 8 = false ∧
    ¬ InGen origCircuit xAllZero (.gate 8) := by
  have hf : evalGate origCircuit xAllZero 8 = false := by decide
  refine ⟨hf, ?_⟩
  intro hin
  have ht := (sac_magma_equiv origCircuit xAllZero origCircuit_acyclic (by decide)).mp hin
  rw [hf] at ht; cases ht

#print axioms soundness
#print axioms completeness_with_hs_bound
#print axioms sac_magma_equiv
#print axioms liftShape_hs
#print axioms spine_hs_bound
#print axioms sac_to_r9_hs_bound
#print axioms origCircuit_acyclic
#print axioms reviewer_counterexample_verified
#print axioms origCircuit_all_zero_false
end SacMagma
