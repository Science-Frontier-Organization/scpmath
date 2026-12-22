import Std
/- No mathlib. Standalone formalization for SCPmath Phase 5 (T5.6):
   Fixed binary history alphabet Sigma_X = {false, true} dual-trie tree automaton
   A_bin(S, op, B, t, P) over arbitrary finite magma (S, op, B, t) and padding size P:
   1. Dual HS = 1 left-comb binary tries:
      - (L0, L0, false) enters the B-trie; L_b left-comb steps generate any b_i in B
        with HS = 1.
      - (L0, L0, true) enters the P-padding trie; L_P left-comb steps generate any
        reachable dead padding state D_i (i < P) with HS = 1.
   2. Soundness for ARBITRARY mark budget d >= 1:
      if t is NOT in the magma closure Gen(op, B), then for EVERY history tree T
      and EVERY multi-mark query tree q (arbitrary number of marks!), the output
      of A_bin on (T, q) is ALWAYS false (exactly 1 constant-0 answer table).
   3. Completeness & exact HS preservation:
      if t is in Gen(op, B) via a magma derivation tree D of HS <= H, then lifting
      every leaf of D to its HS = 1 B-trie yields a tree T' with evalU(T') = elem t
      and HS(T') = H + 1; combining (T', T', true) yields W with HS(T_W) = H + 2;
      attaching an m-bit left-comb spine yields 2^m pairwise distinct single-mark
      INDEX answer tables on a shared skeleton of HS <= H + 2 (so H = B + 1 => HS <= B + 3). -/
namespace FixedBinTrie
set_option maxHeartbeats 4000000

/-! ## Shapes, HS, trees, and magma derivation trees -/

inductive Shape where
  | leaf : Shape
  | node : Shape → Shape → Shape
  deriving DecidableEq

def Shape.size : Shape → Nat
  | .leaf => 1
  | .node l r => 1 + l.size + r.size

def hsStep (a b : Nat) : Nat :=
  if a = b then a + 1 else max a b

def Shape.hs : Shape → Nat
  | .leaf => 0
  | .node l r => hsStep l.hs r.hs

theorem hsStep_succ_succ (a b : Nat) : hsStep (a + 1) (b + 1) = hsStep a b + 1 := by
  unfold hsStep; split <;> split <;> omega

theorem hsStep_zero_right {a : Nat} (ha : 1 ≤ a) : hsStep a 0 = a := by
  unfold hsStep; split <;> omega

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

def spinePath : Nat → Path
  | 0 => .here
  | k + 1 => .left (spinePath k)

/-! ## Magma closure & derivation trees -/

inductive MagmaTree (S : Type) where
  | base (s : S) : MagmaTree S
  | combine (l r : MagmaTree S) : MagmaTree S

def MagmaTree.eval {S : Type} (op : S → S → S) : MagmaTree S → S
  | .base s => s
  | .combine l r => op (l.eval op) (r.eval op)

def MagmaTree.hs {S : Type} : MagmaTree S → Nat
  | .base _ => 0
  | .combine l r => hsStep l.hs r.hs

def MagmaTree.allBaseIn {S : Type} (B : List S) : MagmaTree S → Prop
  | .base s => s ∈ B
  | .combine l r => l.allBaseIn B ∧ r.allBaseIn B

inductive Gen {S : Type} (op : S → S → S) (B : List S) : S → Prop where
  | base {s : S} (h : s ∈ B) : Gen op B s
  | mul {u v : S} : Gen op B u → Gen op B v → Gen op B (op u v)

/-! ## Binary bit-vector decoding (MSB-first list of Bool) -/

def bitsToNat : List Bool → Nat
  | [] => 0
  | b :: bs => bitsToNat bs + (if b then 2 ^ bs.length else 0)

def natToBits : Nat → Nat → List Bool
  | 0, _ => []
  | k + 1, n => (n % 2 == 1) :: natToBits k (n / 2)

-- Clean LSB-first decoding (exact inverse of natToBits!)
def bitsToNatLSB : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNatLSB bs

theorem natToBits_length (k n : Nat) : (natToBits k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [natToBits, ih]

theorem bitsToNatLSB_natToBits (k n : Nat) (hn : n < 2 ^ k) :
    bitsToNatLSB (natToBits k n) = n := by
  induction k generalizing n with
  | zero =>
    simp only [Nat.pow_zero] at hn
    have : n = 0 := by omega
    subst this; rfl
  | succ k ih =>
    simp only [natToBits, bitsToNatLSB]
    have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
    have hdiv : n / 2 < 2 ^ k := by omega
    rw [ih (n / 2) hdiv]
    have hmod : n % 2 < 2 := Nat.mod_lt n (by decide)
    by_cases h1 : n % 2 = 1 <;> simp [h1] <;> omega

-- Append-reversed helper: walking left-comb bottom-up collects bits in reverse!
def bitsToNatRev (bits : List Bool) : Nat := bitsToNatLSB bits.reverse

/-! ## Fixed Binary Alphabet Dual-Trie Automaton A_bin(S, op, B, t, P) -/

-- Bit-widths Lb, Lp >= 1 are explicit parameters (representing ceil(log2 max(|B|, 2)), ceil(log2 max(P, 2))).
-- States store partial bit paths of length < Lb (for B-trie) or < Lp (for P-trie) as List Bool.
inductive BinState (S : Type) (P : Nat) where
  | L0 : BinState S P
  | W : BinState S P
  | A0 : BinState S P
  | A1 : BinState S P
  | D : BinState S P
  | elem (s : S) : BinState S P
  | trieB (bits : List Bool) : BinState S P
  | trieP (bits : List Bool) : BinState S P
  | pad (i : Fin P) : BinState S P
  deriving DecidableEq

def binOut {S : Type} {P : Nat} : BinState S P → Bool
  | .A1 => true
  | _ => false

section BinAut
variable {S : Type} [DecidableEq S]

def binStepU {P : Nat} (op : S → S → S) (B : List S) (t : S) (Lb Lp : Nat)
    (ql qr : BinState S P) (x : Bool) : BinState S P :=
  match ql, qr with
  | .L0, .L0 => if x then .trieP [] else .trieB []
  | .trieB bits, .L0 =>
    let bits' := x :: bits
    if bits'.length < Lb then .trieB bits'
    else
      let idx := bitsToNatRev bits'
      if h : idx < B.length then .elem (B[idx]) else .D
  | .trieP bits, .L0 =>
    let bits' := x :: bits
    if bits'.length < Lp then .trieP bits'
    else
      let idx := bitsToNatRev bits'
      if h : idx < P then .pad ⟨idx, h⟩ else .D
  | .elem u, .elem v =>
    if x then
      if u = t ∧ v = t then .W else .D
    else
      .elem (op u v)
  | .W, .L0 => .W
  | .A0, .L0 => .A0
  | .A1, .L0 => .A1
  | _, _ => .D

def binStepM {P : Nat} (ql qr : BinState S P) (x : Bool) : BinState S P :=
  match ql, qr with
  | .W, .L0 => if x then .A1 else .A0
  | _, _ => .D

def binEvalU {P : Nat} (op : S → S → S) (B : List S) (t : S) (Lb Lp : Nat) :
    Tree Bool → BinState S P
  | .leaf _ => .L0
  | .node x l r => binStepU op B t Lb Lp (binEvalU op B t Lb Lp l) (binEvalU op B t Lb Lp r) x

-- General multi-mark evaluation (query tree of Bool where true = marked, false = blank!)
def binEvalQ {P : Nat} (op : S → S → S) (B : List S) (t : S) (Lb Lp : Nat) :
    Tree Bool → Tree Bool → BinState S P
  | .leaf _, .leaf true => .D
  | .leaf _, .leaf false => .L0
  | .node x l r, .node true lq rq =>
    binStepM (binEvalQ op B t Lb Lp l lq) (binEvalQ op B t Lb Lp r rq) x
  | .node x l r, .node false lq rq =>
    binStepU op B t Lb Lp (binEvalQ op B t Lb Lp l lq) (binEvalQ op B t Lb Lp r rq) x
  | _, _ => .D

-- Single-mark evaluation along a path (matches Phase 2-4 convention!)
def binEvalM {P : Nat} (op : S → S → S) (B : List S) (t : S) (Lb Lp : Nat) :
    Tree Bool → Path → BinState S P
  | .leaf _, _ => .D
  | .node x l r, .here => binStepM (binEvalU op B t Lb Lp l) (binEvalU op B t Lb Lp r) x
  | .node x l r, .left p =>
    binStepU op B t Lb Lp (binEvalM op B t Lb Lp l p) (binEvalU op B t Lb Lp r) x
  | .node x l r, .right p =>
    binStepU op B t Lb Lp (binEvalU op B t Lb Lp l) (binEvalM op B t Lb Lp r p) x

/-! ## Part 1: HS = 1 left-comb trie witnesses for all B and all padding states D_i -/

def leafF : Tree Bool := .leaf false

def trieChain (base : Tree Bool) : List Bool → Tree Bool
  | [] => base
  | b :: bs => .node b (trieChain base bs) leafF

theorem trieChain_hs (base : Tree Bool) (bs : List Bool) (hb : base.shape.hs = 1) :
    (trieChain base bs).shape.hs = 1 := by
  induction bs with
  | nil => exact hb
  | cons b bs ih =>
    simp only [trieChain, Tree.shape, Shape.hs, ih]
    rfl

def trieRootB : Tree Bool := .node false leafF leafF
def trieRootP : Tree Bool := .node true leafF leafF

theorem trieChain_evalU_B {P : Nat} (op : S → S → S) (B : List S) (t : S) (Lb Lp : Nat)
    (bs : List Bool) (hlen : bs.length < Lb) :
    binEvalU (P := P) op B t Lb Lp (trieChain trieRootB bs) = .trieB bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons] at hlen
    have hprev := ih (by omega)
    simp only [trieChain, binEvalU, hprev, leafF, binStepU, List.length_cons, hlen, ite_true]

theorem trieChain_evalU_P {P : Nat} (op : S → S → S) (B : List S) (t : S) (Lb Lp : Nat)
    (bs : List Bool) (hlen : bs.length < Lp) :
    binEvalU (P := P) op B t Lb Lp (trieChain trieRootP bs) = .trieP bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons] at hlen
    have hprev := ih (by omega)
    simp only [trieChain, binEvalU, hprev, leafF, binStepU, List.length_cons, hlen, ite_true]

def baseTrieTree (Lb idx : Nat) : Tree Bool :=
  trieChain trieRootB (natToBits Lb idx).reverse

def padTrieTree (Lp idx : Nat) : Tree Bool :=
  trieChain trieRootP (natToBits Lp idx).reverse

theorem baseTrieTree_hs (Lb idx : Nat) : (baseTrieTree Lb idx).shape.hs = 1 :=
  trieChain_hs trieRootB _ rfl

theorem padTrieTree_hs (Lp idx : Nat) : (padTrieTree Lp idx).shape.hs = 1 :=
  trieChain_hs trieRootP _ rfl

theorem baseTrieTree_evalU {P : Nat} (op : S → S → S) (B : List S) (t : S) (Lb Lp idx : Nat)
    (hLb : 1 ≤ Lb) (hidx_B : idx < B.length) (hidx_pow : idx < 2 ^ Lb) :
    binEvalU (P := P) op B t Lb Lp (baseTrieTree Lb idx) = .elem (B[idx]) := by
  unfold baseTrieTree
  have hrev_len : (natToBits Lb idx).reverse.length = Lb := by rw [List.length_reverse, natToBits_length]
  cases hrev : (natToBits Lb idx).reverse with
  | nil => rw [hrev] at hrev_len; simp at hrev_len; omega
  | cons b bs =>
    have hbs_len : bs.length + 1 = Lb := by rw [hrev] at hrev_len; simpa using hrev_len
    simp only [trieChain, binEvalU, trieChain_evalU_B op B t Lb Lp bs (by omega), leafF, binStepU]
    have hnotlt : ¬((b :: bs).length < Lb) := by simp; omega
    simp only [hnotlt, ite_false]
    have hdec : bitsToNatRev (b :: bs) = idx := by
      unfold bitsToNatRev
      rw [← hrev, List.reverse_reverse]
      exact bitsToNatLSB_natToBits Lb idx hidx_pow
    simp [hdec, hidx_B]

theorem padTrieTree_evalU {P : Nat} (op : S → S → S) (B : List S) (t : S) (Lb Lp idx : Nat)
    (hLp : 1 ≤ Lp) (hidx_P : idx < P) (hidx_pow : idx < 2 ^ Lp) :
    binEvalU (P := P) op B t Lb Lp (padTrieTree Lp idx) = .pad ⟨idx, hidx_P⟩ := by
  unfold padTrieTree
  have hrev_len : (natToBits Lp idx).reverse.length = Lp := by rw [List.length_reverse, natToBits_length]
  cases hrev : (natToBits Lp idx).reverse with
  | nil => rw [hrev] at hrev_len; simp at hrev_len; omega
  | cons b bs =>
    have hbs_len : bs.length + 1 = Lp := by rw [hrev] at hrev_len; simpa using hrev_len
    simp only [trieChain, binEvalU, trieChain_evalU_P op B t Lb Lp bs (by omega), leafF, binStepU]
    have hnotlt : ¬((b :: bs).length < Lp) := by simp; omega
    simp only [hnotlt, ite_false]
    have hdec : bitsToNatRev (b :: bs) = idx := by
      unfold bitsToNatRev
      rw [← hrev, List.reverse_reverse]
      exact bitsToNatLSB_natToBits Lp idx hidx_pow
    simp [hdec, hidx_P]

/-! ## Part 2: Soundness for ARBITRARY mark budget d >= 1 (zero leakage!) -/

def SafeState {P : Nat} (op : S → S → S) (B : List S) : BinState S P → Prop
  | .W => False
  | .A0 => False
  | .A1 => False
  | .elem u => Gen op B u
  | _ => True

theorem binStepU_safe {P : Nat} (op : S → S → S) (B : List S) (t : S) (Lb Lp : Nat)
    (ht : ¬ Gen op B t) {ql qr : BinState S P} (hl : SafeState op B ql) (hr : SafeState op B qr)
    (x : Bool) : SafeState op B (binStepU op B t Lb Lp ql qr x) := by
  cases ql <;> cases qr <;> simp only [SafeState] at hl hr
  all_goals first
    | exact False.elim hl
    | exact False.elim hr
    | (simp only [binStepU]; trivial)
    | skip
  · -- L0, L0
    simp only [binStepU]; cases x <;> trivial
  · -- elem u, elem v
    rename_i u v
    simp only [binStepU]
    cases x with
    | false => exact Gen.mul hl hr
    | true =>
      by_cases hu : u = t ∧ v = t
      · exfalso; exact ht (hu.1 ▸ hl)
      · simp [hu, SafeState]
  · -- trieB bits, L0
    simp only [binStepU]
    split
    · trivial
    · split
      · exact Gen.base (List.getElem_mem _)
      · trivial
  · -- trieP bits, L0
    simp only [binStepU]
    split
    · trivial
    · split <;> trivial

omit [DecidableEq S] in
theorem binStepM_safe {P : Nat} (op : S → S → S) (B : List S) {ql qr : BinState S P}
    (hl : SafeState op B ql) (x : Bool) : SafeState op B (binStepM ql qr x) := by
  cases ql <;> cases qr <;> simp only [SafeState] at hl
  all_goals first | exact False.elim hl | (simp only [binStepM]; trivial)

theorem abin_soundness_any_query {P : Nat} (op : S → S → S) (B : List S) (t : S) (Lb Lp : Nat)
    (ht : ¬ Gen op B t) (T q : Tree Bool) :
    SafeState op B (binEvalQ (P := P) op B t Lb Lp T q) := by
  induction T generalizing q with
  | leaf x =>
    cases q with
    | leaf b => cases b <;> trivial
    | node _ _ _ => trivial
  | node x l r ihl ihr =>
    cases q with
    | leaf _ => trivial
    | node y lq rq =>
      cases y with
      | true => exact binStepM_safe op B (ihl lq) x
      | false => exact binStepU_safe op B t Lb Lp ht (ihl lq) (ihr rq) x

theorem abin_soundness_out_false {P : Nat} (op : S → S → S) (B : List S) (t : S) (Lb Lp : Nat)
    (ht : ¬ Gen op B t) (T q : Tree Bool) :
    binOut (binEvalQ (P := P) op B t Lb Lp T q) = false := by
  have hs := abin_soundness_any_query (P := P) op B t Lb Lp ht T q
  cases h : binEvalQ (P := P) op B t Lb Lp T q <;> rw [h] at hs
  · rfl
  · exact False.elim hs
  · exact False.elim hs
  · exact False.elim hs
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

/-! ## Part 3: Completeness, exact HS + 2 bound, and INDEX encoding -/

private theorem indexOf_lt_and_get {α : Type} [DecidableEq α] (L : List α) (x : α) (hx : x ∈ L) :
    ∃ idx, ∃ h : idx < L.length, L[idx] = x := by
  induction L with
  | nil => cases hx
  | cons a as ih =>
    by_cases he : a = x
    · exact ⟨0, by simp, he⟩
    · have hmem : x ∈ as := by
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hm
        · exact absurd rfl he
        · exact hm
      obtain ⟨idx, hlt, hget⟩ := ih hmem
      exact ⟨idx + 1, by simp; omega, hget⟩

theorem lift_magmaTree {P : Nat} (op : S → S → S) (B : List S) (t : S) (Lb Lp : Nat)
    (hLb : 1 ≤ Lb) (hBpow : B.length ≤ 2 ^ Lb)
    (D : MagmaTree S) (hD : D.allBaseIn B) :
    ∃ T : Tree Bool,
      T.shape.hs = D.hs + 1 ∧
      binEvalU (P := P) op B t Lb Lp T = .elem (D.eval op) := by
  induction D with
  | base s =>
    obtain ⟨idx, hlt, hget⟩ := indexOf_lt_and_get B s hD
    refine ⟨baseTrieTree Lb idx, by simp [MagmaTree.hs, baseTrieTree_hs], ?_⟩
    rw [baseTrieTree_evalU op B t Lb Lp idx hLb hlt (by omega), hget]
    rfl
  | combine l r ihl ihr =>
    obtain ⟨Tl, hhsL, heL⟩ := ihl hD.1
    obtain ⟨Tr, hhsR, heR⟩ := ihr hD.2
    refine ⟨.node false Tl Tr, ?_, ?_⟩
    · simp only [Tree.shape, Shape.hs, hhsL, hhsR, MagmaTree.hs]
      exact hsStep_succ_succ l.hs r.hs
    · simp only [binEvalU, heL, heR, binStepU, MagmaTree.eval]
      rfl

-- Attach m-bit left-comb spine onto base tree `TW` (evaluating to W):
def indexSpine (TW : Tree Bool) : List Bool → Tree Bool
  | [] => TW
  | b :: bs => .node b (indexSpine TW bs) leafF

theorem indexSpine_shape (TW : Tree Bool) (bs₁ bs₂ : List Bool) (hlen : bs₁.length = bs₂.length) :
    (indexSpine TW bs₁).shape = (indexSpine TW bs₂).shape := by
  induction bs₁ generalizing bs₂ with
  | nil => cases bs₂ with | nil => rfl | cons _ _ => simp at hlen
  | cons _ as ih =>
    cases bs₂ with
    | nil => simp at hlen
    | cons _ bs =>
      simp only [List.length_cons] at hlen
      simp [indexSpine, Tree.shape, ih bs (by omega)]

theorem indexSpine_hs (TW : Tree Bool) (bs : List Bool) (hpos : 1 ≤ TW.shape.hs) :
    (indexSpine TW bs).shape.hs = TW.shape.hs := by
  induction bs with
  | nil => rfl
  | cons _ bs ih =>
    simp only [indexSpine, Tree.shape, Shape.hs, leafF, ih]
    exact hsStep_zero_right hpos

theorem indexSpine_evalU {P : Nat} (op : S → S → S) (B : List S) (t : S) (Lb Lp : Nat)
    (TW : Tree Bool) (hW : binEvalU (P := P) op B t Lb Lp TW = .W) (bs : List Bool) :
    binEvalU (P := P) op B t Lb Lp (indexSpine TW bs) = .W := by
  induction bs with
  | nil => exact hW
  | cons b bs ih => simp [indexSpine, binEvalU, ih, leafF, binStepU]

private theorem indexSpine_evalM_state {P : Nat} (op : S → S → S) (B : List S) (t : S) (Lb Lp : Nat)
    (TW : Tree Bool) (hW : binEvalU (P := P) op B t Lb Lp TW = .W)
    (bs : List Bool) (j : Nat) (hj : j < bs.length) :
    binEvalM (P := P) op B t Lb Lp (indexSpine TW bs) (spinePath j) =
      if bs[j] then .A1 else .A0 := by
  induction bs generalizing j with
  | nil => simp at hj
  | cons b bs ih =>
    cases j with
    | zero =>
      simp only [indexSpine, spinePath, binEvalM, indexSpine_evalU op B t Lb Lp TW hW bs, leafF, binStepM]
      cases b <;> rfl
    | succ j' =>
      simp only [List.length_cons] at hj
      have hp := ih j' (by omega)
      simp only [indexSpine, spinePath, binEvalM, hp, leafF]
      cases hbit : bs[j'] <;> simp [hbit, binEvalU, binStepU]

theorem indexSpine_evalM_bit {P : Nat} (op : S → S → S) (B : List S) (t : S) (Lb Lp : Nat)
    (TW : Tree Bool) (hW : binEvalU (P := P) op B t Lb Lp TW = .W)
    (bs : List Bool) (j : Nat) (hj : j < bs.length) :
    binOut (binEvalM (P := P) op B t Lb Lp (indexSpine TW bs) (spinePath j)) = bs[j] := by
  rw [indexSpine_evalM_state op B t Lb Lp TW hW bs j hj]
  cases bs[j] <;> rfl

-- End-to-end completeness theorem: MagmaTree of HS <= H => exact INDEX family at HS <= H + 2!
theorem abin_completeness_index_hs {P : Nat} (op : S → S → S) (B : List S) (t : S) (Lb Lp : Nat)
    (hLb : 1 ≤ Lb) (hBpow : B.length ≤ 2 ^ Lb)
    (D : MagmaTree S) (hD : D.allBaseIn B) (ht : D.eval op = t) :
    ∃ TW : Tree Bool,
      TW.shape.hs = D.hs + 2 ∧
      (∀ bs₁ bs₂ : List Bool, bs₁.length = bs₂.length →
        (indexSpine TW bs₁).shape = (indexSpine TW bs₂).shape) ∧
      (∀ bs : List Bool, (indexSpine TW bs).shape.hs = D.hs + 2) ∧
      (∀ (bs : List Bool) (j : Nat) (hj : j < bs.length),
        binOut (binEvalM (P := P) op B t Lb Lp (indexSpine TW bs) (spinePath j)) = bs[j]) := by
  obtain ⟨Tt, hhsT, heT⟩ := lift_magmaTree (P := P) op B t Lb Lp hLb hBpow D hD
  rw [ht] at heT
  let TW : Tree Bool := .node true Tt Tt
  have hTW_hs : TW.shape.hs = D.hs + 2 := by
    simp only [TW, Tree.shape, Shape.hs, hhsT, hsStep, ite_true]
  have hTW_W : binEvalU (P := P) op B t Lb Lp TW = .W := by
    simp [TW, binEvalU, heT, binStepU]
  refine ⟨TW, hTW_hs, fun bs₁ bs₂ h => indexSpine_shape TW bs₁ bs₂ h, ?_, ?_⟩
  · intro bs; rw [indexSpine_hs TW bs (by omega), hTW_hs]
  · intro bs j hj; exact indexSpine_evalM_bit op B t Lb Lp TW hTW_W bs j hj

end BinAut

/-! ## Axiom audit -/
#print axioms baseTrieTree_hs
#print axioms padTrieTree_hs
#print axioms baseTrieTree_evalU
#print axioms padTrieTree_evalU
#print axioms abin_soundness_out_false
#print axioms abin_completeness_index_hs

end FixedBinTrie
