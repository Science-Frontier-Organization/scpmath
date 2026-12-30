import FirstBatch.VI.LogClosure

namespace FirstBatch.VI
open Phase7B Phase7B.Uniform Phase7B.Probe Phase6B.Boolean
noncomputable section


/-! Fixed-arity queries as ordinary single-input logspace computations.
Quadratic keys are injective, and code size is polynomial in the data. -/

namespace Keys

def pair (a b : ℕ) := (a+b)^2+a
def diag := lowerRoot 1 2
def fst (i : ℕ) := i-(diag i)^2
def snd (i : ℕ) := diag i-fst i

theorem diag_pair (a b : ℕ) : diag (pair a b) = a+b := by
  have h (j : ℕ) : diag (pair a b) ≤ j ↔ (a+b)^2+a < (j+1)^2 := by
    rw [diag,← lower_test (by decide : 0 < 2),pow_one,pair]
  refine Nat.le_antisymm ((h _).mpr ?_) (Nat.le_of_not_lt (fun e => ?_))
  · rw [pow_two (a+b+1),Nat.add_mul,Nat.mul_add,one_mul,mul_one,←pow_two]
    omega
  have q := (h _).mp (Nat.le_refl _)
  have v : diag (pair a b) + 1 ≤ a+b := e
  exact (Nat.not_lt_of_ge ((Nat.pow_le_pow_left v 2).trans (Nat.le_add_right _ _))) q

@[simp] theorem fst_pair (a b : ℕ) : fst (pair a b) = a := by
  rw [fst,diag_pair,pair,Nat.add_sub_cancel_left]

@[simp] theorem snd_pair (a b : ℕ) : snd (pair a b) = b := by
  rw [snd,diag_pair,fst_pair,Nat.add_sub_cancel_left]

theorem diagonal : LogMap diag := (lemmaC1 1 (by decide : 0<2)).1
theorem first : LogMap fst := LogMap.identity.sub (diagonal.power 2)
theorem second : LogMap snd := diagonal.sub first

theorem encode {F G} (a : LogMap F) (b : LogMap G) : LogMap (fun n => pair (F n) (G n)) :=
  ((a.add b).power 2).add a

def key (n k p i : ℕ) := pair n (pair k (pair p i))

/-- One fixed machine for all input lengths, levels, gates and port numbers. -/
def Direct (R : ℕ → ℕ → ℕ → ℕ → ℕ) :=
  ∃ Q, LogMap Q ∧ ∀ n k p i, Q (key n k p i) = R n k p i

theorem direct_iff (R : ℕ → ℕ → ℕ → ℕ → ℕ) :
    Direct R ↔ ∀ {N K P I}, LogMap N → LogMap K → LogMap P → LogMap I →
      LogMap (fun v => R (N v) (K v) (P v) (I v)) := by
  constructor
  · rintro ⟨Q,gen,ok⟩ N K P I a b c d
    simp_rw [← ok]
    exact gen.comp (encode a (encode b (encode c d)))
  · intro h
    refine ⟨_, h first (first.comp second) (first.comp (second.comp second))
      (second.comp (second.comp second)), ?_⟩
    intro n k p i
    simp [key]

theorem Direct.prefix {R} (r : Direct R) {U} (u : LogMap U) :
    Direct (fun n k p i => R (U n) k p i) :=
  (direct_iff _).mpr (fun a b c d => (direct_iff _).mp r (u.comp a) b c d)

#print axioms direct_iff
end Keys
end
end FirstBatch.VI
