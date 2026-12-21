import Std
/- No mathlib. Standalone formalization for R9 Phase 2:
   - Abstract left-spine tree R9 readout (mirroring Revision.R9 in Separation.lean).
   - Lemma C for the candidate GEN automaton A(S, op, B, t): when t in <B>,
     same-shape T_t / T_V side-branches along a left spine starting from W
     produce an arbitrary-length linear-size INDEX encoding with exact single-mark
     readout and injective answer tables. -/
namespace TreeIndex
set_option maxHeartbeats 2000000

def getBit : List Bool → Nat → Option Bool
  | [], _ => none
  | b :: _, 0 => some b
  | _ :: bs, k + 1 => getBit bs k

theorem getBit_ext {bs₁ bs₂ : List Bool} (hlen : bs₁.length = bs₂.length)
    (h : ∀ k, k < bs₁.length → getBit bs₁ k = getBit bs₂ k) : bs₁ = bs₂ := by
  induction bs₁ generalizing bs₂ with
  | nil =>
    cases bs₂ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons b₁ t₁ ih =>
    cases bs₂ with
    | nil => simp at hlen
    | cons b₂ t₂ =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have h0 := h 0 (by simp)
      simp only [getBit, Option.some.injEq] at h0
      subst h0
      have htail := ih hlen (fun k hk => h (k + 1) (by simp; omega))
      rw [htail]

section AbstractSpine
variable {Q O : Type}

def applySpine (stepU : Bool → Q → Q) (w : Q) : List Bool → Q
  | [] => w
  | b :: bs => stepU b (applySpine stepU w bs)

def applySpineMarked (stepU stepM : Bool → Q → Q) (w : Q) : List Bool → Nat → Q
  | [], _ => w
  | b :: bs, 0 => stepM b (applySpine stepU w bs)
  | b :: bs, k + 1 => stepU b (applySpineMarked stepU stepM w bs k)

theorem repeat_fixed_spine (stepU : Bool → Q → Q) (s : Q)
    (h : ∀ b, stepU b s = s) (bs : List Bool) :
    applySpine stepU s bs = s := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [applySpine, ih, h]

theorem tree_R9_readout (stepU stepM : Bool → Q → Q) (obs : Q → O)
    (w : Q) (pq : Bool → Q)
    (anchor : ∀ b, stepU b w = w)
    (stable : ∀ i b, stepU b (pq i) = pq i)
    (readable : ∀ i, stepM i w = pq i)
    (distinct : obs (pq false) ≠ obs (pq true))
    (bs : List Bool) (k : Nat) (hk : k < bs.length) :
    obs (applySpineMarked stepU stepM w bs k) = obs (pq true) ↔
      getBit bs k = some true := by
  induction bs generalizing k with
  | nil => simp at hk
  | cons b bs ih =>
    cases k with
    | zero =>
      simp only [applySpineMarked, repeat_fixed_spine stepU w anchor, readable, getBit]
      cases b <;> simp [distinct]
    | succ k' =>
      simp only [List.length_cons] at hk
      have hk' : k' < bs.length := by omega
      have hstate : ∃ i, applySpineMarked stepU stepM w bs k' = pq i := by
        clear ih hk distinct obs
        induction bs generalizing k' with
        | nil => simp at hk'
        | cons c cs ihc =>
          cases k' with
          | zero =>
            exact ⟨c, by simp [applySpineMarked, repeat_fixed_spine stepU w anchor, readable]⟩
          | succ k'' =>
            simp only [List.length_cons] at hk'
            obtain ⟨i, hi⟩ := ihc k'' (by omega)
            exact ⟨i, by simp [applySpineMarked, hi, stable]⟩
      obtain ⟨i, hi⟩ := hstate
      simp only [applySpineMarked, hi, stable, getBit]
      rw [← ih k' hk']
      simp [hi]

end AbstractSpine

/-! ## Concrete Candidate Construction Lemma C -/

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

theorem vshape_size_ge_3 {s : Shape} (hs : IsVShape s) : s.size ≥ 3 := by
  induction hs with
  | cherry => decide
  | merge _ _ ihl ihr => simp [Shape.size]; omega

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

def spinePath : Nat → Path
  | 0 => .here
  | k + 1 => .left (spinePath k)

section CandidateIndex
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

def witnessW : Tree (GSym S) :=
  .node .W (.leaf .V) (.node .V (.leaf .V) (.leaf .V))

theorem vshape_allVTree_evalU (B : S → Bool) (op : S → S → S) (t : S)
    {s : Shape} (hs : IsVShape s) : evalU B op t (allVTree s) = .V := by
  induction hs with
  | cherry => rfl
  | merge _ _ ihl ihr => simp [allVTree, evalU, ihl, ihr, stepU]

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

def encodeTree (TW Tt TV : Tree (GSym S)) : List Bool → Tree (GSym S)
  | [] => TW
  | b :: bs => .node .V (encodeTree TW Tt TV bs) (if b then TV else Tt)

omit [DecidableEq S] in
theorem encodeTree_sameShape (TW Tt TV : Tree (GSym S))
    (hsh : Tt.shape = TV.shape) {bs₁ bs₂ : List Bool}
    (hlen : bs₁.length = bs₂.length) :
    (encodeTree TW Tt TV bs₁).shape = (encodeTree TW Tt TV bs₂).shape := by
  induction bs₁ generalizing bs₂ with
  | nil =>
    cases bs₂ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons b₁ t₁ ih =>
    cases bs₂ with
    | nil => simp at hlen
    | cons b₂ t₂ =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [encodeTree, Tree.shape, ih hlen]
      cases b₁ <;> cases b₂ <;> simp [hsh]

omit [DecidableEq S] in
theorem encodeTree_size (TW Tt TV : Tree (GSym S))
    (hW : TW.shape.size = 5) (hsh : Tt.shape = TV.shape) (bs : List Bool) :
    (encodeTree TW Tt TV bs).shape.size = 5 + bs.length * (Tt.shape.size + 1) := by
  induction bs with
  | nil => simp [encodeTree, hW]
  | cons b bs ih =>
    simp only [encodeTree, Tree.shape, Shape.size, List.length_cons, ih]
    have hbr : (if b then TV else Tt).shape.size = Tt.shape.size := by
      cases b <;> simp [hsh]
    rw [hbr, Nat.add_mul, Nat.one_mul]
    omega

omit [DecidableEq S] in
theorem spinePath_valid (TW Tt TV : Tree (GSym S)) (bs : List Bool) (k : Nat)
    (hk : k < bs.length) :
    ValidPos (encodeTree TW Tt TV bs).shape (spinePath k) := by
  induction bs generalizing k with
  | nil => simp at hk
  | cons b bs ih =>
    cases k with
    | zero => trivial
    | succ k' =>
      simp only [List.length_cons] at hk
      exact ih k' (by omega)

theorem encodeTree_evalU (B : S → Bool) (op : S → S → S) (t : S)
    (TW Tt TV : Tree (GSym S))
    (hW : evalU B op t TW = .W)
    (ht : evalU B op t Tt = .elem t)
    (hV : evalU B op t TV = .V) (bs : List Bool) :
    evalU B op t (encodeTree TW Tt TV bs) = .W := by
  induction bs with
  | nil => exact hW
  | cons b bs ih =>
    simp only [encodeTree, evalU, ih]
    cases b <;> simp [ht, hV, stepU]

private theorem encodeTree_evalM_eq (B : S → Bool) (op : S → S → S) (t : S)
    (TW Tt TV : Tree (GSym S))
    (hW : evalU B op t TW = .W)
    (ht : evalU B op t Tt = .elem t)
    (hV : evalU B op t TV = .V)
    (bs : List Bool) (k : Nat) (hk : k < bs.length) :
    evalM B op t (encodeTree TW Tt TV bs) (spinePath k) =
      if getBit bs k = some true then .A else .D := by
  induction bs generalizing k with
  | nil => simp at hk
  | cons b bs ih =>
    cases k with
    | zero =>
      simp only [encodeTree, spinePath, evalM,
        encodeTree_evalU B op t TW Tt TV hW ht hV bs, getBit]
      cases b <;> simp [ht, hV, stepM]
    | succ k' =>
      simp only [List.length_cons] at hk
      have hk' : k' < bs.length := by omega
      simp only [encodeTree, spinePath, evalM, ih k' hk', getBit]
      by_cases hg : getBit bs k' = some true <;> cases b <;> simp [hg, ht, hV, stepU]

theorem encodeTree_readout (B : S → Bool) (op : S → S → S) (t : S)
    (TW Tt TV : Tree (GSym S))
    (hW : evalU B op t TW = .W)
    (ht : evalU B op t Tt = .elem t)
    (hV : evalU B op t TV = .V)
    (bs : List Bool) (k : Nat) (hk : k < bs.length) :
    outState (evalM B op t (encodeTree TW Tt TV bs) (spinePath k)) = true ↔
      getBit bs k = some true := by
  rw [encodeTree_evalM_eq B op t TW Tt TV hW ht hV bs k hk]
  by_cases hg : getBit bs k = some true <;> simp [hg, outState]

private theorem getBit_some_of_lt (bs : List Bool) (k : Nat) (hk : k < bs.length) :
    ∃ b : Bool, getBit bs k = some b := by
  induction bs generalizing k with
  | nil => simp at hk
  | cons b bs ih =>
    cases k with
    | zero => exact ⟨b, rfl⟩
    | succ k' =>
      simp only [List.length_cons] at hk
      exact ih k' (by omega)

theorem encodeTree_ansTable_injective (B : S → Bool) (op : S → S → S) (t : S)
    (TW Tt TV : Tree (GSym S))
    (hW : evalU B op t TW = .W)
    (ht : evalU B op t Tt = .elem t)
    (hV : evalU B op t TV = .V)
    {bs₁ bs₂ : List Bool} (hlen : bs₁.length = bs₂.length)
    (heq : ∀ k, k < bs₁.length →
      outState (evalM B op t (encodeTree TW Tt TV bs₁) (spinePath k)) =
      outState (evalM B op t (encodeTree TW Tt TV bs₂) (spinePath k))) :
    bs₁ = bs₂ := by
  apply getBit_ext hlen
  intro k hk
  obtain ⟨b1, hb1⟩ := getBit_some_of_lt bs₁ k hk
  obtain ⟨b2, hb2⟩ := getBit_some_of_lt bs₂ k (hlen ▸ hk)
  have h1 := encodeTree_readout B op t TW Tt TV hW ht hV bs₁ k hk
  have h2 := encodeTree_readout B op t TW Tt TV hW ht hV bs₂ k (hlen ▸ hk)
  have he := heq k hk
  rw [hb1, hb2]
  cases b1 <;> cases b2
  · rfl
  · have hr2 : outState (evalM B op t (encodeTree TW Tt TV bs₂) (spinePath k)) = true :=
      h2.mpr (by simp [hb2])
    rw [← he] at hr2
    have := h1.mp hr2
    simp [hb1] at this
  · have hr1 : outState (evalM B op t (encodeTree TW Tt TV bs₁) (spinePath k)) = true :=
      h1.mpr (by simp [hb1])
    rw [he] at hr1
    have := h2.mp hr1
    simp [hb2] at this
  · rfl

theorem positive_index_family (B : S → Bool) (op : S → S → S) (t : S)
    (ht : InGen B op t) :
    ∃ c : Nat, c ≥ 3 ∧ ∃ enc : List Bool → Tree (GSym S),
      (∀ bs, (enc bs).shape.size = 5 + bs.length * (c + 1)) ∧
      (∀ bs₁ bs₂, bs₁.length = bs₂.length → (enc bs₁).shape = (enc bs₂).shape) ∧
      (∀ bs k, k < bs.length →
        ValidPos (enc bs).shape (spinePath k) ∧
        (outState (evalM B op t (enc bs) (spinePath k)) = true ↔
          getBit bs k = some true)) ∧
      (∀ bs₁ bs₂, bs₁.length = bs₂.length →
        (∀ p, outState (evalM B op t (enc bs₁) p) =
              outState (evalM B op t (enc bs₂) p)) →
        bs₁ = bs₂) := by
  obtain ⟨Tt, hvs, hval⟩ := inGen_exists_vshape B op t ht
  let TV : Tree (GSym S) := allVTree Tt.shape
  have hsh : Tt.shape = TV.shape := (allVTree_shape Tt.shape).symm
  have hV : evalU B op t TV = .V := vshape_allVTree_evalU B op t hvs
  have hW : evalU B op t witnessW = .W := rfl
  have hWsize : (witnessW (S := S)).shape.size = 5 := rfl
  refine ⟨Tt.shape.size, vshape_size_ge_3 hvs, encodeTree witnessW Tt TV, ?_, ?_, ?_, ?_⟩
  · intro bs
    exact encodeTree_size witnessW Tt TV hWsize hsh bs
  · intro bs₁ bs₂ hlen
    exact encodeTree_sameShape witnessW Tt TV hsh hlen
  · intro bs k hk
    exact ⟨spinePath_valid witnessW Tt TV bs k hk,
      encodeTree_readout B op t witnessW Tt TV hW hval hV bs k hk⟩
  · intro bs₁ bs₂ hlen heq
    exact encodeTree_ansTable_injective B op t witnessW Tt TV hW hval hV hlen
      (fun k _ => heq (spinePath k))

end CandidateIndex

#print axioms getBit_ext
#print axioms repeat_fixed_spine
#print axioms tree_R9_readout
#print axioms encodeTree_sameShape
#print axioms encodeTree_size
#print axioms spinePath_valid
#print axioms encodeTree_evalU
#print axioms encodeTree_readout
#print axioms encodeTree_ansTable_injective
#print axioms positive_index_family
end TreeIndex
